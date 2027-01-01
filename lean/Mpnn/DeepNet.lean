import Mpnn.Deep
/-!
# The translation as a VP-CCS term

`dnet G L` is the network `⟦G, M, L⟧` of the paper as a term of the calculus of
`Mpnn.Deep`: vertex processes are calls `V_v^1(ι(λ_V(v)))` of the definitions
`defs G L`, whose bodies are the send and receive schemas followed by
`let a = AGG_t(ms(y_1, …, y_k)) in let h' = φ_t(x, a) in Ack`; relays and the
controller are closed terms; all internal channels are restricted at top level.

`dnet_den`: the term denotes the network `netProc G M L` of the shallow fragment, so
the two are strongly bisimilar (`den_fwd`, `den_bwd`).

`dnet_terminates`, `dnet_yields`: termination and the observable output
(Theorem `thm:main`, Corollary `cor:obs`) for the term, in the labelled transition
system with the rules Let, Def, and Res.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-! ### Variables -/

def vx : Var := 0
def va : Var := 1
def vh : Var := 2
def vz : Var := 3
def vy (i : Nat) : Var := i + 4

/-! ### Terms -/

/-- Send schema, with the state given by the expression `ex`. -/
def dsend (G : Graph XV XE) (t v : Nat) (ex : Expr XV XE H Msg A) :
    List Nat → DProc XV XE H Msg A → DProc XV XE H Msg A
  | [], K => K
  | u :: us, K =>
    .out (.c t v u) (.mu t ex (.const (.ea (G.eattr v u)))) (dsend G t v ex us K)

/-- Receive schema, binding `y_i, y_{i+1}, …`. -/
def drecv (t v : Nat) : List Nat → Nat → DProc XV XE H Msg A → DProc XV XE H Msg A
  | [], _, K => K
  | u :: us, i, K => .inp (.d t u v) (vy i) (drecv t v us (i + 1) K)

/-- `ms(y_i, …, y_{i+n-1})`. -/
def msOf : Nat → Nat → Expr XV XE H Msg A
  | _, 0 => .msNil
  | i, n + 1 => .msCons (.var (vy i)) (msOf (i + 1) n)

/-- The messages `acc` followed by the collection `e`. -/
def msApp : List Msg → Expr XV XE H Msg A → Expr XV XE H Msg A
  | [], e => e
  | m :: r, e => .msCons (.const (.msg m)) (msApp r e)

/-- `Ack_{v,t}`. -/
def dack (L t v : Nat) : DProc XV XE H Msg A :=
  if t = L then .out (.q t v) (.const .unit) (.out (.o v) (.var vh) .nil)
  else .out (.q t v) (.const .unit) (.inp (.g t v) vz (.call (v, t + 1) [.var vh]))

/-- `let a = AGG_t(E) in let h' = φ_t(EX, a) in Ack_{v,t}`. -/
def dupd (L t v : Nat) (E EX : Expr XV XE H Msg A) : DProc XV XE H Msg A :=
  .let_ va (.agg t E) (.let_ vh (.phi t EX (.var va)) (dack L t v))

/-- Body of the definition `V_v^t(x)`. -/
def dbody (G : Graph XV XE) (L t v : Nat) : DProc XV XE H Msg A :=
  dsend G t v (.var vx) (G.nbrs v)
    (drecv t v (G.nbrs v) 0 (dupd L t v (msOf 0 (G.nbrs v).length) (.var vx)))

/-- The definition environment `{V_v^t(x) ≝ …}`. -/
def defs (G : Graph XV XE) (L : Nat) : Defs XV XE H Msg A :=
  fun X => ([vx], dbody G L X.2 X.1)

def dparAll : List (DProc XV XE H Msg A) → DProc XV XE H Msg A
  | [] => .nil
  | p :: ps => .par p (dparAll ps)

/-- Relay `c(x). d̄⟨x⟩. 0`. -/
def drelay (t u v : Nat) : DProc XV XE H Msg A :=
  .inp (.c t u v) vx (.out (.d t u v) (.var vx) .nil)

def dackAll (t : Nat) : List Nat → DProc XV XE H Msg A → DProc XV XE H Msg A
  | [], K => K
  | v :: vs, K => .inp (.q t v) vz (dackAll t vs K)

/-- Controller with `r` rounds remaining, at round `t`. -/
def dctrl (G : Graph XV XE) : Nat → Nat → DProc XV XE H Msg A
  | 0, _ => .nil
  | r + 1, t =>
    dackAll t G.verts <|
      if r = 0 then .nil
      else dparAll ((G.verts.map fun v => .out (.g t v) (.const .unit) .nil) ++
        [dctrl G r (t + 1)])

/-- The network without its restriction. -/
def dnetBody (G : Graph XV XE) (L : Nat) : DProc XV XE H Msg A :=
  dparAll ((G.verts.map fun v => .call (v, 1) [.iota (.const (.va (G.vattr v)))]) ++
    ((List.range L).flatMap fun i => G.edges.map fun e => drelay (i + 1) e.1 e.2) ++
    [dctrl G L 1])

/-- `⟦G, M, L⟧ = (𝒱 | ℛ | B₁) \ A` as a term. -/
def dnet (G : Graph XV XE) (L : Nat) : DProc XV XE H Msg A :=
  .res Internal (dnetBody G L)

/-! ### Substitution on the schemas -/

theorem msOf_subst (x : Var) (w : DVal XV XE H Msg A) :
    ∀ (n i : Nat), (∀ j, i ≤ j → x ≠ vy j) → (msOf i n : Expr XV XE H Msg A).subst x w = msOf i n
  | 0, _, _ => rfl
  | n + 1, i, h => by
    have hi : vy i ≠ x := fun e => h i (Nat.le_refl i) e.symm
    simp only [msOf, Expr.subst, hi, ↓reduceIte]
    rw [msOf_subst x w n (i + 1) fun j hj => h j (Nat.le_of_succ_le hj)]

theorem msApp_subst (x : Var) (w : DVal XV XE H Msg A) (e : Expr XV XE H Msg A) :
    ∀ acc : List Msg, (msApp acc e).subst x w = msApp acc (e.subst x w)
  | [] => rfl
  | m :: r => by simp only [msApp, Expr.subst]; rw [msApp_subst x w e r]

theorem msApp_snoc (m : Msg) (e : Expr XV XE H Msg A) :
    ∀ acc : List Msg, msApp acc (.msCons (.const (.msg m)) e) = msApp (acc ++ [m]) e
  | [] => rfl
  | a :: r => by simp only [msApp, List.cons_append]; rw [msApp_snoc m e r]

theorem eval_msApp (M : Model XV XE H Msg A) :
    ∀ acc : List Msg, (msApp acc (.msNil : Expr XV XE H Msg A)).eval M = some (.ms acc)
  | [] => rfl
  | m :: r => by simp only [msApp, Expr.eval]; rw [eval_msApp M r]

theorem dsend_subst (G : Graph XV XE) (t v : Nat) (ex : Expr XV XE H Msg A) (x : Var)
    (w : DVal XV XE H Msg A) :
    ∀ (us : List Nat) (K : DProc XV XE H Msg A),
      (dsend G t v ex us K).subst x w = dsend G t v (ex.subst x w) us (K.subst x w)
  | [], _ => rfl
  | u :: us, K => by
    simp only [dsend, DProc.subst, Expr.subst]
    rw [dsend_subst G t v ex x w us K]

theorem drecv_subst (t v : Nat) (x : Var) (w : DVal XV XE H Msg A) :
    ∀ (us : List Nat) (i : Nat) (K : DProc XV XE H Msg A), (∀ j, i ≤ j → x ≠ vy j) →
      (drecv t v us i K).subst x w = drecv t v us i (K.subst x w)
  | [], _, _, _ => rfl
  | u :: us, i, K, h => by
    have hi : vy i ≠ x := fun e => h i (Nat.le_refl i) e.symm
    simp only [drecv, DProc.subst, hi, ↓reduceIte]
    rw [drecv_subst t v x w us (i + 1) K fun j hj => h j (Nat.le_of_succ_le hj)]

theorem dack_subst (L t v : Nat) (x : Var) (w : DVal XV XE H Msg A) (h₁ : vh ≠ x) (h₂ : vz ≠ x) :
    (dack L t v : DProc XV XE H Msg A).subst x w = dack L t v := by
  unfold dack
  split <;> simp [DProc.subst, Expr.subst, h₁, h₂]

theorem dupd_subst (L t v : Nat) (E EX : Expr XV XE H Msg A) (x : Var)
    (w : DVal XV XE H Msg A) (h₀ : va ≠ x) (h₁ : vh ≠ x) (h₂ : vz ≠ x) :
    (dupd L t v E EX).subst x w = dupd L t v (E.subst x w) (EX.subst x w) := by
  simp [dupd, DProc.subst, Expr.subst, h₀, h₁, dack_subst L t v x w h₁ h₂]

/-! ### The vertex definitions denote the vertex processes -/

theorem den_dsend {Δ : Defs XV XE H Msg A} (G : Graph XV XE) (M : Model XV XE H Msg A)
    (t v : Nat) (h : H) {K : DProc XV XE H Msg A} {k : Proc H Msg} (hK : Den Δ M K k) :
    ∀ us : List Nat, Den Δ M (dsend G t v (.const (.st h)) us K) (sendAll G M t v h us k)
  | [] => hK
  | u :: us =>
    Den.out (w := .msg (M.μ t h (G.eattr v u))) (by simp [Expr.eval, emb])
      (by simp [sortOk]) (den_dsend G M t v h hK us)

theorem den_drecv {Δ : Defs XV XE H Msg A} (M : Model XV XE H Msg A) (L t v : Nat)
    (EX : Expr XV XE H Msg A) (hEX : ∀ x w, EX.subst x w = EX)
    (Kf : List Msg → Proc H Msg)
    (hbase : ∀ msgs, Den Δ M (dupd L t v (msApp msgs .msNil) EX) (Kf msgs)) :
    ∀ (us : List Nat) (i : Nat) (acc : List Msg),
      Den Δ M (drecv t v us i (dupd L t v (msApp acc (msOf i us.length)) EX))
        (recvAll t v us acc Kf)
  | [], i, acc => hbase acc
  | u :: us, i, acc => by
    refine Den.inp fun w hs => ?_
    cases w with
    | unit => simp [sortOk] at hs
    | st _ => simp [sortOk] at hs
    | msg m =>
      have hy : ∀ j, i + 1 ≤ j → vy i ≠ vy j := by
        intro j hj e
        have e' : i + 4 = j + 4 := e
        omega
      rw [drecv_subst t v (vy i) _ us (i + 1) _ hy,
        dupd_subst L t v _ _ (vy i) _ (by simp [va, vy]) (by simp [vh, vy]) (by simp [vz, vy]),
        msApp_subst, hEX]
      have : ((msOf i (u :: us).length : Expr XV XE H Msg A).subst (vy i)
          (emb (Val.msg m : Val H Msg))) = .msCons (.const (.msg m)) (msOf (i + 1) us.length) := by
        simp only [List.length_cons, msOf, Expr.subst, ↓reduceIte, emb]
        rw [msOf_subst (vy i) _ us.length (i + 1) hy]
      rw [this, msApp_snoc]
      exact den_drecv M L t v EX hEX Kf hbase us (i + 1) (acc ++ [m])

theorem den_upd (G : Graph XV XE) (M : Model XV XE H Msg A) (L t v k : Nat) (htk : t + k = L)
    (ih : k ≠ 0 → ∀ h', Den (defs G L) M ((dbody G L (t + 1) v).subst vx (.st h'))
      (vert G M k (t + 1) v h'))
    (h : H) (msgs : List Msg) :
    Den (defs G L) M (dupd L t v (msApp msgs .msNil) (.const (.st h)))
      (let h' := M.φ t h (M.agg t msgs)
       if k = 0 then .out (.q t v) .unit (.out (.o v) (.st h') .nil)
       else .out (.q t v) .unit (.inp (.g t v) fun _ => vert G M k (t + 1) v h')) := by
  refine Den.let_ (v := .agg (M.agg t msgs)) (by simp [Expr.eval, eval_msApp]) ?_
  have e1 : (DProc.let_ vh (.phi t (.const (.st h)) (.var va)) (dack L t v) :
      DProc XV XE H Msg A).subst va (.agg (M.agg t msgs)) =
      .let_ vh (.phi t (.const (.st h)) (.const (.agg (M.agg t msgs)))) (dack L t v) := by
    simp [DProc.subst, Expr.subst, show vh ≠ va by decide, dack_subst L t v va _ (by decide) (by decide)]
  rw [e1]
  refine Den.let_ (v := .st (M.φ t h (M.agg t msgs))) (by simp [Expr.eval]) ?_
  by_cases hk : k = 0
  · have htL : t = L := by omega
    simp only [hk, ite_true]
    have e2 : (dack L t v : DProc XV XE H Msg A).subst vh (.st (M.φ t h (M.agg t msgs))) =
        .out (.q t v) (.const .unit) (.out (.o v) (.const (.st (M.φ t h (M.agg t msgs)))) .nil) := by
      simp [dack, htL, DProc.subst, Expr.subst]
    rw [e2]
    exact Den.out (w := .unit) (by simp [Expr.eval, emb]) (by simp [sortOk])
      (Den.out (w := .st _) (by simp [Expr.eval, emb]) (by simp [sortOk]) Den.nil)
  · have htL : t ≠ L := by omega
    simp only [hk, ite_false]
    have e2 : (dack L t v : DProc XV XE H Msg A).subst vh (.st (M.φ t h (M.agg t msgs))) =
        .out (.q t v) (.const .unit)
          (.inp (.g t v) vz (.call (v, t + 1) [.const (.st (M.φ t h (M.agg t msgs)))])) := by
      simp [dack, htL, DProc.subst, Expr.subst, vz, vh]
    rw [e2]
    refine Den.out (w := .unit) (by simp [Expr.eval, emb]) (by simp [sortOk]) (Den.inp fun w _ => ?_)
    have e3 : (DProc.call (v, t + 1) [.const (.st (M.φ t h (M.agg t msgs)))] :
        DProc XV XE H Msg A).subst vz (emb w) =
        .call (v, t + 1) [.const (.st (M.φ t h (M.agg t msgs)))] := by
      simp [DProc.subst, Expr.subst]
    rw [e3]
    exact Den.call (vs := [.st (M.φ t h (M.agg t msgs))]) (by simp [evals, Expr.eval])
      (by simp [defs]) (ih hk _)

/-- The body of `V_v^t`, applied to a state, denotes the vertex process. -/
theorem den_vert (G : Graph XV XE) (M : Model XV XE H Msg A) (L v : Nat) :
    ∀ (k t : Nat) (h : H), t + k = L →
      Den (defs G L) M ((dbody G L t v).subst vx (.st h)) (vert G M (k + 1) t v h) := by
  intro k
  induction k with
  | zero =>
    intro t h htk
    exact den_vert_aux G M L v 0 t h htk (fun hk => absurd rfl hk)
  | succ k ih =>
    intro t h htk
    exact den_vert_aux G M L v (k + 1) t h htk (fun _ h' => ih (t + 1) h' (by omega))
where
  den_vert_aux (G : Graph XV XE) (M : Model XV XE H Msg A) (L v k t : Nat) (h : H)
      (htk : t + k = L)
      (ih : k ≠ 0 → ∀ h', Den (defs G L) M ((dbody G L (t + 1) v).subst vx (.st h'))
        (vert G M k (t + 1) v h')) :
      Den (defs G L) M ((dbody G L t v).subst vx (.st h)) (vert G M (k + 1) t v h) := by
    have hy : ∀ j, 0 ≤ j → vx ≠ vy j := by
      intro j _ e
      have e' : (0 : Nat) = j + 4 := e
      omega
    have hx : ((Expr.var vx : Expr XV XE H Msg A).subst vx (.st h)) = .const (.st h) := by
      simp [Expr.subst]
    unfold dbody
    rw [dsend_subst, drecv_subst t v vx _ _ 0 _ hy,
      dupd_subst L t v _ _ vx _ (by simp [va, vx]) (by simp [vh, vx]) (by simp [vz, vx]),
      msOf_subst vx _ _ 0 hy, hx]
    unfold vert
    apply den_dsend
    exact den_drecv M L t v (.const (.st h)) (fun _ _ => rfl) _
      (den_upd G M L t v k htk ih h) (G.nbrs v) 0 []

/-! ### Relays, controller, and the whole network -/

theorem den_drelay {Δ : Defs XV XE H Msg A} (M : Model XV XE H Msg A) (t u v : Nat) :
    Den Δ M (drelay t u v) (relay t u v) := by
  refine Den.inp fun w hs => ?_
  have e : (DProc.out (.d t u v) (.var vx) .nil : DProc XV XE H Msg A).subst vx (emb w) =
      .out (.d t u v) (.const (emb w)) .nil := by
    simp [DProc.subst, Expr.subst]
  rw [e]
  refine Den.out (by simp [Expr.eval]) ?_ Den.nil
  cases w <;> simp [sortOk] at hs ⊢

theorem dackAll_subst (t : Nat) (x : Var) (w : DVal XV XE H Msg A) {K : DProc XV XE H Msg A}
    (hK : K.subst x w = K) : ∀ vs : List Nat, (dackAll t vs K).subst x w = dackAll t vs K
  | [] => hK
  | v :: vs => by
    simp only [dackAll, DProc.subst]
    split
    · rfl
    · rw [dackAll_subst t x w hK vs]

theorem drel_subst (t : Nat) (x : Var) (w : DVal XV XE H Msg A) {c : DProc XV XE H Msg A}
    (hc : c.subst x w = c) : ∀ vs : List Nat,
      (dparAll ((vs.map fun v => DProc.out (.g t v) (.const .unit) .nil) ++ [c])).subst x w =
        dparAll ((vs.map fun v => DProc.out (.g t v) (.const .unit) .nil) ++ [c])
  | [] => by simp [dparAll, DProc.subst, hc]
  | v :: vs => by
    simp only [List.map_cons, List.cons_append, dparAll, DProc.subst, Expr.subst]
    rw [drel_subst t x w hc vs]

theorem dctrl_subst (G : Graph XV XE) (x : Var) (w : DVal XV XE H Msg A) :
    ∀ r t : Nat, (dctrl G r t : DProc XV XE H Msg A).subst x w = dctrl G r t
  | 0, _ => rfl
  | r + 1, t => by
    unfold dctrl
    apply dackAll_subst
    by_cases hr : r = 0
    · simp [hr, DProc.subst]
    · simp only [hr, ite_false]
      exact drel_subst t x w (dctrl_subst G x w r (t + 1)) _

theorem den_dackAll {Δ : Defs XV XE H Msg A} (M : Model XV XE H Msg A) (t : Nat)
    {K : DProc XV XE H Msg A} {k : Proc H Msg} (hK : ∀ x w, K.subst x w = K)
    (hD : Den Δ M K k) : ∀ vs : List Nat, Den Δ M (dackAll t vs K) (ackAll t vs k)
  | [] => hD
  | v :: vs => by
    refine Den.inp fun w _ => ?_
    rw [dackAll_subst t vz _ (hK _ _) vs]
    exact den_dackAll M t hK hD vs

theorem den_parAll_map {Δ : Defs XV XE H Msg A} (M : Model XV XE H Msg A) {α : Type}
    (f : α → DProc XV XE H Msg A) (g : α → Proc H Msg)
    {l₂ : List (DProc XV XE H Msg A)} {m₂ : List (Proc H Msg)}
    (h₂ : Den Δ M (dparAll l₂) (parAll m₂)) :
    ∀ l : List α, (∀ x ∈ l, Den Δ M (f x) (g x)) →
      Den Δ M (dparAll (l.map f ++ l₂)) (parAll (l.map g ++ m₂))
  | [], _ => h₂
  | x :: xs, h => by
    simp only [List.map_cons, List.cons_append, dparAll, parAll]
    exact Den.par (h x (by simp)) (den_parAll_map M f g h₂ xs fun y hy => h y (by simp [hy]))

theorem den_parAll_flatMap {Δ : Defs XV XE H Msg A} (M : Model XV XE H Msg A) {α β : Type}
    (es : List β) (f : α → β → DProc XV XE H Msg A) (g : α → β → Proc H Msg)
    (hfg : ∀ i e, Den Δ M (f i e) (g i e))
    {l₂ : List (DProc XV XE H Msg A)} {m₂ : List (Proc H Msg)}
    (h₂ : Den Δ M (dparAll l₂) (parAll m₂)) :
    ∀ l : List α,
      Den Δ M (dparAll ((l.flatMap fun i => es.map (f i)) ++ l₂))
        (parAll ((l.flatMap fun i => es.map (g i)) ++ m₂))
  | [] => h₂
  | i :: is => by
    simp only [List.flatMap_cons, List.append_assoc]
    exact den_parAll_map M (f i) (g i) (den_parAll_flatMap M es f g hfg h₂ is) es
      fun e _ => hfg i e

theorem den_dctrl {Δ : Defs XV XE H Msg A} (G : Graph XV XE) (M : Model XV XE H Msg A) :
    ∀ r t : Nat, Den Δ M (dctrl G r t) (ctrl G r t)
  | 0, _ => Den.nil
  | r + 1, t => by
    unfold dctrl ctrl
    by_cases hr : r = 0
    · simp only [hr, ite_true]
      exact den_dackAll M t (fun _ _ => rfl) Den.nil _
    · simp only [hr, ite_false]
      refine den_dackAll M t (fun x w => drel_subst t x w (dctrl_subst G x w r (t + 1)) _) ?_ _
      exact den_parAll_map M _ _ (Den.par (den_dctrl G M r (t + 1)) Den.nil) _
        fun v _ => Den.out (w := .unit) (by simp [Expr.eval, emb]) (by simp [sortOk]) Den.nil

/-- The body of the network term denotes the network process. -/
theorem den_dnetBody (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hL : 1 ≤ L) :
    Den (defs G L) M (dnetBody G L) (netProc G M L) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  unfold dnetBody netProc network
  simp only [List.append_assoc]
  refine den_parAll_map M _ _ ?_ _ fun v _ => ?_
  · exact den_parAll_flatMap M G.edges (fun i e => drelay (i + 1) e.1 e.2)
      (fun i e => relay (i + 1) e.1 e.2) (fun i e => den_drelay M _ _ _)
      (Den.par (den_dctrl G M (k + 1) 1) Den.nil) _
  · exact Den.call (vs := [.st (M.ι (G.vattr v))]) (by simp [evals, Expr.eval])
      (by simp [defs]) (den_vert G M (k + 1) v k 1 _ (by omega))

/-- The network term and the network process are related by the bisimulation. -/
theorem dnet_den (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hL : 1 ≤ L) :
    DenR (defs G L) M (dnet G L) (netProc G M L) :=
  ⟨_, rfl, den_dnetBody G M L hL⟩

/-! ### Main results for the term -/

/-- A sequence of internal transitions of terms, lifted along the bisimulation. -/
noncomputable def liftSeq {Δ : Defs XV XE H Msg A} {M : Model XV XE H Msg A}
    (f : Nat → DProc XV XE H Msg A) (hf : ∀ n, DTrans Δ M (f n) .tau (f (n + 1)))
    (p₀ : Proc H Msg) (h₀ : DenR Δ M (f 0) p₀) : (n : Nat) → {p : Proc H Msg // DenR Δ M (f n) p}
  | 0 => ⟨p₀, h₀⟩
  | n + 1 =>
    ⟨Classical.choose (denR_fwd (liftSeq f hf p₀ h₀ n).2 (hf n)),
     (Classical.choose_spec (denR_fwd (liftSeq f hf p₀ h₀ n).2 (hf n))).2⟩

/-- Termination (Theorem `thm:main`(1)) for the term: no infinite sequence of internal
transitions, in the transition system with the rules Let, Def, and Res. -/
theorem dnet_terminates (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty)
    (hL : 1 ≤ L) :
    ¬ ∃ f : Nat → DProc XV XE H Msg A, f 0 = dnet G L ∧
        ∀ n, DTrans (defs G L) M (f n) .tau (f (n + 1)) := by
  rintro ⟨f, h0, hf⟩
  have h₀ : DenR (defs G L) M (f 0) (netProc G M L) := h0 ▸ dnet_den G M L hL
  refine network_lts_terminates G M L hG hL
    ⟨fun n => (liftSeq f hf _ h₀ n).1, rfl, fun n => ?_⟩
  exact (Classical.choose_spec (denR_fwd (liftSeq f hf _ h₀ n).2 (hf n))).1.1

/-- Observable output (Corollary `cor:obs`) for the term: every stable term reachable
from `⟦G, M, L⟧` by internal transitions offers exactly the outputs `(o_w, h_w^{(L)})`. -/
theorem dnet_yields (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty)
    (hL : 1 ≤ L) {D : DProc XV XE H Msg A} (hs : DTaus (defs G L) M (dnet G L) D)
    (hst : DStable (defs G L) M D) (ch : Chan) (v : Val H Msg) :
    (∃ D', DTrans (defs G L) M D (.out ch v) D') ↔
      ∃ w, w < G.n ∧ ch = Chan.o w ∧ v = .st (hid G M L w) := by
  obtain ⟨p, tp, hD⟩ := denR_taus hs (dnet_den G M L hL)
  rw [denR_obs hD]
  exact network_yields G M L hG hL tp (denR_stable hD hst) ch v

end Mpnn
