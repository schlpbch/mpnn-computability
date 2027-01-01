import Mpnn.Lts
/-!
# VP-CCS with its syntax: expressions, `let`, definitions, restriction

A deep embedding of the calculus of the paper (Section "A Restricted Value-Passing
CCS"): data values of all sorts, first-order expressions over the signature of an MPNN
with named variables and substitution, and processes with output and input prefixes,
parallel composition, restriction, `let`, and calls of defined process identifiers.
`DTrans` is the early labelled transition system with the rules Out, In, Par, Com, Res,
Let, and Def.

Channels are sorted: `c` and `d` carry messages, `q` and `g` the unit, `o` states.
Labels therefore carry communicable values (`Val`), embedded into data values by `emb`.

`Den P p` relates a process term `P` to a process `p` of the shallow fragment
(`Proc`, where values and continuations are computed by Lean functions).
`den_fwd` and `den_bwd` show that `Den` is a strong bisimulation between `DTrans`
and `Trans`, for all labels that respect the channel sorts. Rules Let and Def are
thus administrative: they add no transitions of their own.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-- Data values: the unit, messages, states, aggregates, vertex and edge attributes,
and finite collections of messages. -/
inductive DVal (XV XE H Msg A : Type)
  | unit
  | msg (m : Msg)
  | st (h : H)
  | agg (a : A)
  | va (x : XV)
  | ea (e : XE)
  | ms (l : List Msg)

/-- Communicable values as data values. -/
def emb : Val H Msg → DVal XV XE H Msg A
  | .unit  => .unit
  | .msg m => .msg m
  | .st h  => .st h

theorem emb_inj {w w' : Val H Msg} (h : (emb w : DVal XV XE H Msg A) = emb w') : w = w' := by
  cases w <;> cases w' <;> simp [emb] at h ⊢ <;> exact h

abbrev Var := Nat

/-- Expressions over the signature `ι, μ_t, AGG_t, φ_t` and the collection formers. -/
inductive Expr (XV XE H Msg A : Type)
  | var (x : Var)
  | const (v : DVal XV XE H Msg A)
  | iota (e : Expr XV XE H Msg A)
  | mu (t : Nat) (e₁ e₂ : Expr XV XE H Msg A)
  | agg (t : Nat) (e : Expr XV XE H Msg A)
  | phi (t : Nat) (e₁ e₂ : Expr XV XE H Msg A)
  | msNil
  | msCons (e es : Expr XV XE H Msg A)

/-- Evaluation `e ⇓ v` of closed, well-sorted expressions. -/
def Expr.eval (M : Model XV XE H Msg A) : Expr XV XE H Msg A → Option (DVal XV XE H Msg A)
  | .var _ => none
  | .const v => some v
  | .iota e =>
    match e.eval M with
    | some (.va x) => some (.st (M.ι x))
    | _ => none
  | .mu t e₁ e₂ =>
    match e₁.eval M, e₂.eval M with
    | some (.st h), some (.ea e) => some (.msg (M.μ t h e))
    | _, _ => none
  | .agg t e =>
    match e.eval M with
    | some (.ms l) => some (.agg (M.agg t l))
    | _ => none
  | .phi t e₁ e₂ =>
    match e₁.eval M, e₂.eval M with
    | some (.st h), some (.agg a) => some (.st (M.φ t h a))
    | _, _ => none
  | .msNil => some (.ms [])
  | .msCons e es =>
    match e.eval M, es.eval M with
    | some (.msg m), some (.ms l) => some (.ms (m :: l))
    | _, _ => none

/-- Substitution `e[v/x]` of a value for a variable. -/
def Expr.subst (x : Var) (v : DVal XV XE H Msg A) : Expr XV XE H Msg A → Expr XV XE H Msg A
  | .var y => if y = x then .const v else .var y
  | .const w => .const w
  | .iota e => .iota (e.subst x v)
  | .mu t e₁ e₂ => .mu t (e₁.subst x v) (e₂.subst x v)
  | .agg t e => .agg t (e.subst x v)
  | .phi t e₁ e₂ => .phi t (e₁.subst x v) (e₂.subst x v)
  | .msNil => .msNil
  | .msCons e es => .msCons (e.subst x v) (es.subst x v)

/-- Evaluation of an argument list. -/
def evals (M : Model XV XE H Msg A) :
    List (Expr XV XE H Msg A) → Option (List (DVal XV XE H Msg A))
  | [] => some []
  | e :: es =>
    match e.eval M, evals M es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Process identifiers. The translation uses `(v, t)` for `V_v^t`. -/
abbrev Ident := Nat × Nat

/-- VP-CCS processes. -/
inductive DProc (XV XE H Msg A : Type)
  | nil
  | out (a : Chan) (e : Expr XV XE H Msg A) (P : DProc XV XE H Msg A)
  | inp (a : Chan) (x : Var) (P : DProc XV XE H Msg A)
  | par (P Q : DProc XV XE H Msg A)
  | res (R : Chan → Prop) (P : DProc XV XE H Msg A)
  | let_ (x : Var) (e : Expr XV XE H Msg A) (P : DProc XV XE H Msg A)
  | call (X : Ident) (args : List (Expr XV XE H Msg A))

/-- Substitution `P[v/x]`. Values are closed, so no capture can occur; an input or
`let` that rebinds `x` stops the substitution. -/
def DProc.subst (x : Var) (v : DVal XV XE H Msg A) : DProc XV XE H Msg A → DProc XV XE H Msg A
  | .nil => .nil
  | .out a e P => .out a (e.subst x v) (P.subst x v)
  | .inp a y P => if y = x then .inp a y P else .inp a y (P.subst x v)
  | .par P Q => .par (P.subst x v) (Q.subst x v)
  | .res R P => .res R (P.subst x v)
  | .let_ y e P => .let_ y (e.subst x v) (if y = x then P else P.subst x v)
  | .call X args => .call X (args.map fun e => e.subst x v)

/-- Substitution for a list of pairwise distinct parameters. -/
def DProc.substL : List (Var × DVal XV XE H Msg A) → DProc XV XE H Msg A → DProc XV XE H Msg A
  | [], P => P
  | (x, v) :: r, P => DProc.substL r (P.subst x v)

/-- A definition environment: parameters and body of each identifier. -/
abbrev Defs (XV XE H Msg A : Type) := Ident → List Var × DProc XV XE H Msg A

/-- Channel sorts: `c`, `d` carry messages, `q`, `g` the unit, `o` states. -/
def sortOk : Chan → Val H Msg → Prop
  | .c _ _ _, .msg _ => True
  | .d _ _ _, .msg _ => True
  | .q _ _,   .unit  => True
  | .g _ _,   .unit  => True
  | .o _,     .st _  => True
  | _,        _      => False

/-- Side condition of rule Res for the restricted set `R`. -/
def Label.passes (R : Chan → Prop) : Label H Msg → Prop
  | .tau      => True
  | .inp ch _ => ¬ R ch
  | .out ch _ => ¬ R ch

/-- The labelled transition system of the paper: rules Out, In, Par, Com (both sides),
Res, Let, Def. -/
inductive DTrans (Δ : Defs XV XE H Msg A) (M : Model XV XE H Msg A) :
    DProc XV XE H Msg A → Label H Msg → DProc XV XE H Msg A → Prop
  | out {a : Chan} {e : Expr XV XE H Msg A} {P : DProc XV XE H Msg A} {w : Val H Msg} :
      e.eval M = some (emb w) → sortOk a w → DTrans Δ M (.out a e P) (.out a w) P
  | inp {a : Chan} {x : Var} {P : DProc XV XE H Msg A} (w : Val H Msg) :
      sortOk a w → DTrans Δ M (.inp a x P) (.inp a w) (P.subst x (emb w))
  | parL {P P' : DProc XV XE H Msg A} {l : Label H Msg} (Q : DProc XV XE H Msg A) :
      DTrans Δ M P l P' → DTrans Δ M (.par P Q) l (.par P' Q)
  | parR (P : DProc XV XE H Msg A) {Q Q' : DProc XV XE H Msg A} {l : Label H Msg} :
      DTrans Δ M Q l Q' → DTrans Δ M (.par P Q) l (.par P Q')
  | comL {P P' Q Q' : DProc XV XE H Msg A} {a : Chan} {w : Val H Msg} :
      DTrans Δ M P (.out a w) P' → DTrans Δ M Q (.inp a w) Q' →
      DTrans Δ M (.par P Q) .tau (.par P' Q')
  | comR {P P' Q Q' : DProc XV XE H Msg A} {a : Chan} {w : Val H Msg} :
      DTrans Δ M P (.inp a w) P' → DTrans Δ M Q (.out a w) Q' →
      DTrans Δ M (.par P Q) .tau (.par P' Q')
  | res {R : Chan → Prop} {P P' : DProc XV XE H Msg A} {l : Label H Msg} :
      DTrans Δ M P l P' → l.passes R → DTrans Δ M (.res R P) l (.res R P')
  | let_ {x : Var} {e : Expr XV XE H Msg A} {P P' : DProc XV XE H Msg A}
      {v : DVal XV XE H Msg A} {l : Label H Msg} :
      e.eval M = some v → DTrans Δ M (P.subst x v) l P' → DTrans Δ M (.let_ x e P) l P'
  | call {X : Ident} {args : List (Expr XV XE H Msg A)} {vs : List (DVal XV XE H Msg A)}
      {P' : DProc XV XE H Msg A} {l : Label H Msg} :
      evals M args = some vs → vs.length = (Δ X).1.length →
      DTrans Δ M (DProc.substL ((Δ X).1.zip vs) (Δ X).2) l P' →
      DTrans Δ M (.call X args) l P'

/-- `Den Δ M P p`: the restriction-free term `P` denotes the process `p` of the shallow
fragment. Outputs are evaluated, input continuations are the substituted bodies, and
`let` and calls are unfolded. -/
inductive Den (Δ : Defs XV XE H Msg A) (M : Model XV XE H Msg A) :
    DProc XV XE H Msg A → Proc H Msg → Prop
  | nil : Den Δ M .nil .nil
  | out {a : Chan} {e : Expr XV XE H Msg A} {P : DProc XV XE H Msg A} {w : Val H Msg}
      {p : Proc H Msg} :
      e.eval M = some (emb w) → sortOk a w → Den Δ M P p → Den Δ M (.out a e P) (.out a w p)
  | inp {a : Chan} {x : Var} {P : DProc XV XE H Msg A} {k : Val H Msg → Proc H Msg} :
      (∀ w, sortOk a w → Den Δ M (P.subst x (emb w)) (k w)) → Den Δ M (.inp a x P) (.inp a k)
  | par {P Q : DProc XV XE H Msg A} {p q : Proc H Msg} :
      Den Δ M P p → Den Δ M Q q → Den Δ M (.par P Q) (.par p q)
  | let_ {x : Var} {e : Expr XV XE H Msg A} {P : DProc XV XE H Msg A}
      {v : DVal XV XE H Msg A} {p : Proc H Msg} :
      e.eval M = some v → Den Δ M (P.subst x v) p → Den Δ M (.let_ x e P) p
  | call {X : Ident} {args : List (Expr XV XE H Msg A)} {vs : List (DVal XV XE H Msg A)}
      {p : Proc H Msg} :
      evals M args = some vs → vs.length = (Δ X).1.length →
      Den Δ M (DProc.substL ((Δ X).1.zip vs) (Δ X).2) p → Den Δ M (.call X args) p

/-- A label respects the channel sorts. Outputs of denoted processes always do. -/
def Label.sorted : Label H Msg → Prop
  | .inp ch v => sortOk ch v
  | _         => True

variable {Δ : Defs XV XE H Msg A} {M : Model XV XE H Msg A}

/-- Outputs of a denoted process respect the channel sorts. -/
theorem den_out_sorted {P : DProc XV XE H Msg A} {p : Proc H Msg} (hD : Den Δ M P p) :
    ∀ {a : Chan} {w : Val H Msg} {p' : Proc H Msg}, Trans p (.out a w) p' → sortOk a w := by
  induction hD with
  | nil => intro a w p' ht; cases ht
  | out _ hs _ _ => intro a w p' ht; cases ht; exact hs
  | inp _ _ => intro a w p' ht; cases ht
  | par _ _ ih₁ ih₂ =>
    intro a w p' ht
    cases ht with
    | parL _ t => exact ih₁ t
    | parR _ t => exact ih₂ t
  | let_ _ _ ih => intro a w p' ht; exact ih ht
  | call _ _ _ ih => intro a w p' ht; exact ih ht

/-- Every transition of a term is a transition of the process it denotes. -/
theorem den_fwd {P P' : DProc XV XE H Msg A} {l : Label H Msg} (ht : DTrans Δ M P l P') :
    ∀ {p : Proc H Msg}, Den Δ M P p → ∃ p', Trans p l p' ∧ Den Δ M P' p' := by
  induction ht with
  | out he _ =>
    intro p hD
    cases hD with
    | out he' _ hP =>
      rw [he] at he'
      cases emb_inj (Option.some.inj he')
      exact ⟨_, Trans.out _ _ _, hP⟩
  | inp w hs =>
    intro p hD
    cases hD with
    | inp hk => exact ⟨_, Trans.inp _ _ w, hk w hs⟩
  | parL Q _ ih =>
    intro p hD
    cases hD with
    | par hP hQ =>
      obtain ⟨p', t, hP'⟩ := ih hP
      exact ⟨_, Trans.parL _ t, Den.par hP' hQ⟩
  | parR P _ ih =>
    intro p hD
    cases hD with
    | par hP hQ =>
      obtain ⟨q', t, hQ'⟩ := ih hQ
      exact ⟨_, Trans.parR _ t, Den.par hP hQ'⟩
  | comL _ _ ih₁ ih₂ =>
    intro p hD
    cases hD with
    | par hP hQ =>
      obtain ⟨p', t₁, hP'⟩ := ih₁ hP
      obtain ⟨q', t₂, hQ'⟩ := ih₂ hQ
      exact ⟨_, Trans.comL t₁ t₂, Den.par hP' hQ'⟩
  | comR _ _ ih₁ ih₂ =>
    intro p hD
    cases hD with
    | par hP hQ =>
      obtain ⟨p', t₁, hP'⟩ := ih₁ hP
      obtain ⟨q', t₂, hQ'⟩ := ih₂ hQ
      exact ⟨_, Trans.comR t₁ t₂, Den.par hP' hQ'⟩
  | res _ _ _ => intro p hD; cases hD
  | let_ he _ ih =>
    intro p hD
    cases hD with
    | let_ he' hP =>
      rw [he] at he'
      cases Option.some.inj he'
      exact ih hP
  | call he _ _ ih =>
    intro p hD
    cases hD with
    | call he' _ hP =>
      rw [he] at he'
      cases Option.some.inj he'
      exact ih hP

/-- Every sort-respecting transition of the denoted process is a transition of the term. -/
theorem den_bwd {P : DProc XV XE H Msg A} {p : Proc H Msg} (hD : Den Δ M P p) :
    ∀ {l : Label H Msg} {p' : Proc H Msg}, Trans p l p' → l.sorted →
      ∃ P', DTrans Δ M P l P' ∧ Den Δ M P' p' := by
  induction hD with
  | nil => intro l p' ht; cases ht
  | out he hs hP _ =>
    intro l p' ht _
    cases ht
    exact ⟨_, DTrans.out he hs, hP⟩
  | inp hk _ =>
    intro l p' ht hl
    cases ht with
    | inp _ _ w => exact ⟨_, DTrans.inp w hl, hk w hl⟩
  | par hP hQ ih₁ ih₂ =>
    intro l p' ht hl
    cases ht with
    | parL _ t =>
      obtain ⟨P', dt, hP'⟩ := ih₁ t hl
      exact ⟨_, DTrans.parL _ dt, Den.par hP' hQ⟩
    | parR _ t =>
      obtain ⟨Q', dt, hQ'⟩ := ih₂ t hl
      exact ⟨_, DTrans.parR _ dt, Den.par hP hQ'⟩
    | comL t₁ t₂ =>
      obtain ⟨P', dt₁, hP'⟩ := ih₁ t₁ trivial
      obtain ⟨Q', dt₂, hQ'⟩ := ih₂ t₂ (den_out_sorted hP t₁)
      exact ⟨_, DTrans.comL dt₁ dt₂, Den.par hP' hQ'⟩
    | comR t₁ t₂ =>
      obtain ⟨P', dt₁, hP'⟩ := ih₁ t₁ (den_out_sorted hQ t₂)
      obtain ⟨Q', dt₂, hQ'⟩ := ih₂ t₂ trivial
      exact ⟨_, DTrans.comR dt₁ dt₂, Den.par hP' hQ'⟩
  | let_ he _ ih =>
    intro l p' ht hl
    obtain ⟨P', dt, hP'⟩ := ih ht hl
    exact ⟨_, DTrans.let_ he dt, hP'⟩
  | call he hlen _ ih =>
    intro l p' ht hl
    obtain ⟨P', dt, hP'⟩ := ih ht hl
    exact ⟨_, DTrans.call he hlen dt, hP'⟩

/-! ### Closed systems: one top-level restriction of the internal channels -/

/-- The set of internal channels: every channel except the outputs `o_v`. -/
def Internal (ch : Chan) : Prop := ch.internal = true

/-- `DenR D p`: `D` is a restriction of the internal channels around a term denoting `p`. -/
def DenR (Δ : Defs XV XE H Msg A) (M : Model XV XE H Msg A) (D : DProc XV XE H Msg A)
    (p : Proc H Msg) : Prop :=
  ∃ B, D = .res Internal B ∧ Den Δ M B p

theorem passes_internal (l : Label H Msg) : l.passes Internal ↔ l.free := by
  cases l <;> simp [Label.passes, Label.free, Internal]

theorem denR_fwd {D D' : DProc XV XE H Msg A} {p : Proc H Msg} {l : Label H Msg}
    (hD : DenR Δ M D p) (ht : DTrans Δ M D l D') :
    ∃ p', RTrans p l p' ∧ DenR Δ M D' p' := by
  obtain ⟨B, rfl, hB⟩ := hD
  cases ht with
  | res t hp =>
    obtain ⟨p', t', hB'⟩ := den_fwd t hB
    exact ⟨p', ⟨t', (passes_internal _).mp hp⟩, _, rfl, hB'⟩

theorem denR_bwd {D : DProc XV XE H Msg A} {p p' : Proc H Msg} {l : Label H Msg}
    (hD : DenR Δ M D p) (ht : RTrans p l p') (hl : l.sorted) :
    ∃ D', DTrans Δ M D l D' ∧ DenR Δ M D' p' := by
  obtain ⟨B, rfl, hB⟩ := hD
  obtain ⟨B', dt, hB'⟩ := den_bwd hB ht.1 hl
  exact ⟨_, DTrans.res dt ((passes_internal _).mpr ht.2), _, rfl, hB'⟩

/-- Sequences of internal transitions of terms. -/
inductive DTaus (Δ : Defs XV XE H Msg A) (M : Model XV XE H Msg A) :
    DProc XV XE H Msg A → DProc XV XE H Msg A → Prop
  | refl (P : DProc XV XE H Msg A) : DTaus Δ M P P
  | head {P Q R : DProc XV XE H Msg A} : DTrans Δ M P .tau Q → DTaus Δ M Q R → DTaus Δ M P R

/-- A term is stable if it has no internal transition. -/
def DStable (Δ : Defs XV XE H Msg A) (M : Model XV XE H Msg A) (P : DProc XV XE H Msg A) : Prop :=
  ∀ P', ¬ DTrans Δ M P .tau P'

theorem denR_taus {D D' : DProc XV XE H Msg A} (hs : DTaus Δ M D D') :
    ∀ {p : Proc H Msg}, DenR Δ M D p → ∃ p', Taus p p' ∧ DenR Δ M D' p' := by
  induction hs with
  | refl P => intro p hD; exact ⟨p, Taus.refl p, hD⟩
  | head t _ ih =>
    intro p hD
    obtain ⟨p₁, t₁, hD₁⟩ := denR_fwd hD t
    obtain ⟨p₂, t₂, hD₂⟩ := ih hD₁
    exact ⟨p₂, Taus.head t₁.1 t₂, hD₂⟩

theorem denR_stable {D : DProc XV XE H Msg A} {p : Proc H Msg} (hD : DenR Δ M D p)
    (hst : DStable Δ M D) : Stable p := by
  intro p' t
  obtain ⟨D', dt, _⟩ := denR_bwd hD (rtrans_tau.mpr t) trivial
  exact hst D' dt

/-- A term and the process it denotes offer the same outputs through the restriction. -/
theorem denR_obs {D : DProc XV XE H Msg A} {p : Proc H Msg} (hD : DenR Δ M D p)
    (ch : Chan) (v : Val H Msg) :
    (∃ D', DTrans Δ M D (.out ch v) D') ↔ ∃ p', RTrans p (.out ch v) p' := by
  constructor
  · rintro ⟨D', dt⟩
    obtain ⟨p', t, _⟩ := denR_fwd hD dt
    exact ⟨p', t⟩
  · rintro ⟨p', t⟩
    obtain ⟨D', dt, _⟩ := denR_bwd hD t trivial
    exact ⟨D', dt⟩

end Mpnn
