import Mpnn.Boundary
import Mpnn.Locality
/-!
# Labelled transition system and its relation to configurations and steps

The early labelled transition system of the paper (Definition `def:lts`),
restricted to the fragment used by the translation: output prefix, input
prefix, parallel composition, and one top-level restriction of all internal
channels. Expressions, `let`, and definition unfolding are evaluated in the
meta-language (input continuations are Lean functions), as in the rest of the
development.

Main results (Proposition `prop:steps`, Corollary `cor:obs`):

* `tau_step`, `step_tau`: `p --τ--> p'` iff `Step (flat p) (flat p')`, up to
  permutation of the components;
* `taus_steps`, `steps_taus`: the same for sequences;
* `stable_iff`: stable processes are terminal configurations;
* `obs_iff`: the outputs offered by `p` are the head outputs of `flat p`;
* `network_lts_terminates`, `network_yields`: the network, as a single
  process, has no infinite sequence of internal steps, and every stable
  process reachable from it offers exactly the final MPNN states.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

inductive Label (H Msg : Type)
  | tau
  | inp (ch : Chan) (v : Val H Msg)
  | out (ch : Chan) (v : Val H Msg)

/-- Rules Out, In, Par (both sides), Com (both sides). -/
inductive Trans : (Proc H Msg) → Label H Msg → (Proc H Msg) → Prop
  | out (ch : Chan) (v : Val H Msg) (k : (Proc H Msg)) : Trans (.out ch v k) (.out ch v) k
  | inp (ch : Chan) (k : Val H Msg → (Proc H Msg)) (v : Val H Msg) : Trans (.inp ch k) (.inp ch v) (k v)
  | parL {p p' : (Proc H Msg)} {l : Label H Msg} (q : (Proc H Msg)) : Trans p l p' → Trans (.par p q) l (.par p' q)
  | parR (p : (Proc H Msg)) {q q' : (Proc H Msg)} {l : Label H Msg} : Trans q l q' → Trans (.par p q) l (.par p q')
  | comL {p p' q q' : (Proc H Msg)} {ch : Chan} {v : Val H Msg} :
      Trans p (.out ch v) p' → Trans q (.inp ch v) q' → Trans (.par p q) .tau (.par p' q')
  | comR {p p' q q' : (Proc H Msg)} {ch : Chan} {v : Val H Msg} :
      Trans p (.inp ch v) p' → Trans q (.out ch v) q' → Trans (.par p q) .tau (.par p' q')

/-- A label passes the top-level restriction of all internal channels. -/
def Label.free : Label H Msg → Prop
  | .tau      => True
  | .inp ch _ => ch.internal = false
  | .out ch _ => ch.internal = false

/-- Rule Res: transitions of `p \ A`, with `A` the set of internal channels. -/
def RTrans (p : (Proc H Msg)) (l : Label H Msg) (p' : (Proc H Msg)) : Prop := Trans p l p' ∧ l.free

theorem rtrans_tau {p p' : (Proc H Msg)} : RTrans p .tau p' ↔ Trans p .tau p' := by
  simp [RTrans, Label.free]

inductive Taus : (Proc H Msg) → (Proc H Msg) → Prop
  | refl (p : (Proc H Msg)) : Taus p p
  | head {a b c : (Proc H Msg)} : Trans a .tau b → Taus b c → Taus a c

def Stable (p : (Proc H Msg)) : Prop := ∀ p', ¬ Trans p .tau p'

/-! ### List lemmas -/

theorem perm_of_mem {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ r, l.Perm (a :: r) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s ++ t, List.perm_middle⟩

theorem perm_split {α : Type} {l1 l2 r : List α} {a : α}
    (h : (l1 ++ l2).Perm (a :: r)) :
    (∃ r1, l1.Perm (a :: r1) ∧ r.Perm (r1 ++ l2)) ∨
    (∃ r2, l2.Perm (a :: r2) ∧ r.Perm (l1 ++ r2)) := by
  have ha : a ∈ l1 ++ l2 := h.symm.subset (by simp)
  rcases List.mem_append.mp ha with h1 | h2
  · left
    obtain ⟨r1, hr1⟩ := perm_of_mem h1
    refine ⟨r1, hr1, ?_⟩
    have : (a :: (r1 ++ l2)).Perm (a :: r) :=
      ((hr1.append_right l2).symm).trans h
    exact (List.Perm.cons_inv this).symm
  · right
    obtain ⟨r2, hr2⟩ := perm_of_mem h2
    refine ⟨r2, hr2, ?_⟩
    have h3 : (l1 ++ l2).Perm (a :: (l1 ++ r2)) :=
      (hr2.append_left l1).trans List.perm_middle
    exact (List.Perm.cons_inv (h3.symm.trans h)).symm

theorem Step.frame_right {a b : List (Proc H Msg)} (c : List (Proc H Msg)) :
    Step a b → Step (a ++ c) (b ++ c)
  | .comm ch v p k rest h1 h2 => by
    refine .comm ch v p k (rest ++ c) (h1.append_right c) ?_
    have := h2.append_right c
    refine this.trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left rest ?_
    rw [← List.append_assoc]
    exact List.perm_append_comm

theorem Step.frame_left {a b : List (Proc H Msg)} (c : List (Proc H Msg)) (h : Step a b) :
    Step (c ++ a) (c ++ b) := by
  have h' := Step.frame_right c h
  cases h' with
  | comm ch v p k rest h1 h2 =>
    exact .comm ch v p k rest (List.perm_append_comm.trans h1)
      (List.perm_append_comm.trans h2)

theorem Step.perm_right {a b b' : List (Proc H Msg)} (h : List.Perm b b') : Step a b → Step a b'
  | .comm ch v p k rest h1 h2 => .comm ch v p k rest h1 (h.symm.trans h2)

/-! ### From transitions to components -/

theorem out_dec {p p' : (Proc H Msg)} {l : Label H Msg} (h : Trans p l p') :
    ∀ ch v, l = .out ch v →
      ∃ k rest, (flat p).Perm (.out ch v k :: rest) ∧ (flat p').Perm (flat k ++ rest) := by
  induction h with
  | out ch' v' k =>
    intro ch v hl
    cases hl
    exact ⟨k, [], by simp [flat], by simp⟩
  | inp ch' k v' => intro ch v hl; cases hl
  | @parL p p' l q _ ih =>
    intro ch v hl
    obtain ⟨k, r, h1, h2⟩ := ih ch v hl
    refine ⟨k, r ++ flat q, ?_, ?_⟩
    · simpa [flat] using h1.append_right (flat q)
    · simpa [flat] using h2.append_right (flat q)
  | @parR p q q' l _ ih =>
    intro ch v hl
    obtain ⟨k, r, h1, h2⟩ := ih ch v hl
    refine ⟨k, flat p ++ r, ?_, ?_⟩
    · exact ((h1.append_left (flat p)).trans List.perm_middle)
    · refine (h2.append_left (flat p)).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right r
  | comL _ _ => intro ch v hl; cases hl
  | comR _ _ => intro ch v hl; cases hl

theorem inp_dec {p p' : (Proc H Msg)} {l : Label H Msg} (h : Trans p l p') :
    ∀ ch v, l = .inp ch v →
      ∃ k rest, (flat p).Perm (.inp ch k :: rest) ∧ (flat p').Perm (flat (k v) ++ rest) := by
  induction h with
  | out ch' v' k => intro ch v hl; cases hl
  | inp ch' k v' =>
    intro ch v hl
    cases hl
    exact ⟨k, [], by simp [flat], by simp⟩
  | @parL p p' l q _ ih =>
    intro ch v hl
    obtain ⟨k, r, h1, h2⟩ := ih ch v hl
    refine ⟨k, r ++ flat q, ?_, ?_⟩
    · simpa [flat] using h1.append_right (flat q)
    · simpa [flat] using h2.append_right (flat q)
  | @parR p q q' l _ ih =>
    intro ch v hl
    obtain ⟨k, r, h1, h2⟩ := ih ch v hl
    refine ⟨k, flat p ++ r, ?_, ?_⟩
    · exact ((h1.append_left (flat p)).trans List.perm_middle)
    · refine (h2.append_left (flat p)).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right r
  | comL _ _ => intro ch v hl; cases hl
  | comR _ _ => intro ch v hl; cases hl

/-- An internal transition is a step of the configuration. -/
theorem tau_step {p p' : (Proc H Msg)} {l : Label H Msg} (h : Trans p l p') :
    l = .tau → Step (flat p) (flat p') := by
  induction h with
  | out ch v k => intro hl; cases hl
  | inp ch k v => intro hl; cases hl
  | @parL p p' l q _ ih => intro hl; exact Step.frame_right (flat q) (ih hl)
  | @parR p q q' l _ ih => intro hl; exact Step.frame_left (flat p) (ih hl)
  | @comL p p' q q' ch v hp hq _ _ =>
    intro _
    obtain ⟨k, r1, a1, a2⟩ := out_dec hp ch v rfl
    obtain ⟨k', r2, b1, b2⟩ := inp_dec hq ch v rfl
    refine .comm ch v k k' (r1 ++ r2) ?_ ?_
    · have := a1.append b1
      refine this.trans ?_
      simp only [List.cons_append]
      exact List.Perm.cons _ List.perm_middle
    · have := a2.append b2
      refine this.trans ?_
      -- (flat k ++ r1) ++ (flat (k' v) ++ r2) ~ r1 ++ r2 ++ flat k ++ flat (k' v)
      have e1 : (flat k ++ r1 ++ (flat (k' v) ++ r2)).Perm (r1 ++ flat k ++ (r2 ++ flat (k' v))) :=
        List.perm_append_comm.append List.perm_append_comm
      refine e1.trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left r1 ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  | @comR p p' q q' ch v hp hq _ _ =>
    intro _
    obtain ⟨k', r1, a1, a2⟩ := inp_dec hp ch v rfl
    obtain ⟨k, r2, b1, b2⟩ := out_dec hq ch v rfl
    refine .comm ch v k k' (r1 ++ r2) ?_ ?_
    · have := a1.append b1
      refine this.trans ?_
      simp only [List.cons_append]
      exact (List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _)
    · have := a2.append b2
      refine this.trans ?_
      have e1 : (flat (k' v) ++ r1 ++ (flat k ++ r2)).Perm (r1 ++ flat (k' v) ++ (r2 ++ flat k)) :=
        List.perm_append_comm.append List.perm_append_comm
      refine e1.trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left r1 ?_
      -- flat (k' v) ++ (r2 ++ flat k) ~ r2 ++ (flat k ++ flat (k' v))
      refine List.perm_append_comm.trans ?_
      simp only [List.append_assoc]
      exact List.Perm.refl _

/-! ### From components to transitions -/

theorem out_enc {ch : Chan} {v : Val H Msg} {k : (Proc H Msg)} :
    ∀ (p : (Proc H Msg)) (rest : List (Proc H Msg)), (flat p).Perm (.out ch v k :: rest) →
      ∃ p', Trans p (.out ch v) p' ∧ (flat p').Perm (flat k ++ rest)
  | .nil, rest, h => by simp [flat] at h
  | .out ch' v' k', rest, h => by
    have hm : Proc.out ch v k ∈ [Proc.out ch' v' k'] := h.symm.subset (by simp)
    simp at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    have hl := h.length_eq
    simp [flat] at hl
    subst hl
    exact ⟨k, .out ch v k, by simp⟩
  | .inp ch' k', rest, h => by
    have hm : Proc.out ch v k ∈ [Proc.inp ch' k'] := h.symm.subset (by simp)
    simp at hm
  | .par p q, rest, h => by
    have h' : (flat p ++ flat q).Perm (Proc.out ch v k :: rest) := h
    rcases perm_split h' with ⟨r1, a, b⟩ | ⟨r2, a, b⟩
    · obtain ⟨p', t, e⟩ := out_enc p r1 a
      refine ⟨.par p' q, .parL q t, ?_⟩
      show (flat p' ++ flat q).Perm _
      refine (e.append_right _).trans ?_
      rw [List.append_assoc]
      exact b.symm.append_left _
    · obtain ⟨q', t, e⟩ := out_enc q r2 a
      refine ⟨.par p q', .parR p t, ?_⟩
      show (flat p ++ flat q').Perm _
      refine (e.append_left _).trans ?_
      refine (?_ : (flat p ++ (flat k ++ r2)).Perm (flat k ++ (flat p ++ r2))).trans
        (b.symm.append_left _)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right r2

theorem inp_enc {ch : Chan} {k : Val H Msg → (Proc H Msg)} (v : Val H Msg) :
    ∀ (p : (Proc H Msg)) (rest : List (Proc H Msg)), (flat p).Perm (.inp ch k :: rest) →
      ∃ p', Trans p (.inp ch v) p' ∧ (flat p').Perm (flat (k v) ++ rest)
  | .nil, rest, h => by simp [flat] at h
  | .inp ch' k', rest, h => by
    have hm : Proc.inp ch k ∈ [Proc.inp ch' k'] := h.symm.subset (by simp)
    simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hl := h.length_eq
    simp [flat] at hl
    subst hl
    exact ⟨k v, .inp ch k v, by simp⟩
  | .out ch' v' k', rest, h => by
    have hm : Proc.inp ch k ∈ [Proc.out ch' v' k'] := h.symm.subset (by simp)
    simp at hm
  | .par p q, rest, h => by
    have h' : (flat p ++ flat q).Perm (Proc.inp ch k :: rest) := h
    rcases perm_split h' with ⟨r1, a, b⟩ | ⟨r2, a, b⟩
    · obtain ⟨p', t, e⟩ := inp_enc v p r1 a
      refine ⟨.par p' q, .parL q t, ?_⟩
      show (flat p' ++ flat q).Perm _
      refine (e.append_right _).trans ?_
      rw [List.append_assoc]
      exact b.symm.append_left _
    · obtain ⟨q', t, e⟩ := inp_enc v q r2 a
      refine ⟨.par p q', .parR p t, ?_⟩
      show (flat p ++ flat q').Perm _
      refine (e.append_left _).trans ?_
      refine (?_ : (flat p ++ (flat (k v) ++ r2)).Perm (flat (k v) ++ (flat p ++ r2))).trans
        (b.symm.append_left _)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right r2

theorem comm_enc {ch : Chan} {v : Val H Msg} {k : (Proc H Msg)} {k' : Val H Msg → (Proc H Msg)} :
    ∀ (p : (Proc H Msg)) (rest : List (Proc H Msg)),
      (flat p).Perm (.out ch v k :: .inp ch k' :: rest) →
      ∃ p', Trans p .tau p' ∧ (flat p').Perm (rest ++ flat k ++ flat (k' v))
  | .nil, rest, h => by simp [flat] at h
  | .out _ _ _, rest, h => by have := h.length_eq; simp [flat] at this
  | .inp _ _, rest, h => by have := h.length_eq; simp [flat] at this
  | .par p q, rest, h => by
    have h' : (flat p ++ flat q).Perm (Proc.out ch v k :: Proc.inp ch k' :: rest) := h
    rcases perm_split h' with ⟨r1, a, b⟩ | ⟨r2, a, b⟩
    · rcases perm_split b.symm with ⟨r1', c, d⟩ | ⟨r2, c, d⟩
      · -- both in p
        have a' : (flat p).Perm (Proc.out ch v k :: Proc.inp ch k' :: r1') :=
          a.trans (List.Perm.cons _ c)
        obtain ⟨p', t, e⟩ := comm_enc p r1' a'
        refine ⟨.par p' q, .parL q t, ?_⟩
        show (flat p' ++ flat q).Perm _
        refine (e.append_right _).trans ?_
        -- r1' ++ fk ++ fk' ++ flat q ~ rest ++ fk ++ fk'
        have : (r1' ++ (flat k ++ flat (k' v)) ++ flat q).Perm
            (r1' ++ flat q ++ (flat k ++ flat (k' v))) := by
          rw [List.append_assoc r1' _ (flat q), List.append_assoc r1' (flat q)]
          exact List.Perm.append_left r1' List.perm_append_comm
        simp only [List.append_assoc] at this ⊢
        exact this.trans (by
          rw [← List.append_assoc]
          exact d.symm.append_right _)
      · -- out in p, inp in q
        obtain ⟨p', t, e⟩ := out_enc p r1 a
        obtain ⟨q', t', e'⟩ := inp_enc v q r2 c
        refine ⟨.par p' q', .comL t t', ?_⟩
        show (flat p' ++ flat q').Perm _
        refine (e.append e').trans ?_
        have e1 : (flat k ++ r1 ++ (flat (k' v) ++ r2)).Perm
            (r1 ++ flat k ++ (r2 ++ flat (k' v))) :=
          List.perm_append_comm.append List.perm_append_comm
        refine e1.trans ?_
        simp only [List.append_assoc]
        have e2 : (r1 ++ (flat k ++ (r2 ++ flat (k' v)))).Perm
            (r1 ++ (r2 ++ (flat k ++ flat (k' v)))) := by
          refine List.Perm.append_left r1 ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        refine e2.trans ?_
        rw [← List.append_assoc]
        exact d.symm.append_right _
    · rcases perm_split b.symm with ⟨r1, c, d⟩ | ⟨r2', c, d⟩
      · -- inp in p, out in q
        obtain ⟨p', t, e⟩ := inp_enc v p r1 c
        obtain ⟨q', t', e'⟩ := out_enc q r2 a
        refine ⟨.par p' q', .comR t t', ?_⟩
        show (flat p' ++ flat q').Perm _
        refine (e.append e').trans ?_
        have e1 : (flat (k' v) ++ r1 ++ (flat k ++ r2)).Perm
            (r1 ++ flat (k' v) ++ (r2 ++ flat k)) :=
          List.perm_append_comm.append List.perm_append_comm
        refine e1.trans ?_
        simp only [List.append_assoc]
        have e2 : (r1 ++ (flat (k' v) ++ (r2 ++ flat k))).Perm
            (r1 ++ (r2 ++ (flat k ++ flat (k' v)))) := by
          refine List.Perm.append_left r1 ?_
          refine List.perm_append_comm.trans ?_
          simp only [List.append_assoc]
          exact List.Perm.refl _
        refine e2.trans ?_
        rw [← List.append_assoc]
        exact d.symm.append_right _
      · -- both in q
        have a' : (flat q).Perm (Proc.out ch v k :: Proc.inp ch k' :: r2') :=
          a.trans (List.Perm.cons _ c)
        obtain ⟨q', t, e⟩ := comm_enc q r2' a'
        refine ⟨.par p q', .parR p t, ?_⟩
        show (flat p ++ flat q').Perm _
        refine (e.append_left _).trans ?_
        simp only [List.append_assoc]
        rw [← List.append_assoc]
        exact d.symm.append_right _

/-- A step of the configuration is an internal transition. -/
theorem step_tau {p : (Proc H Msg)} {cs' : List (Proc H Msg)} (h : Step (flat p) cs') :
    ∃ p', Trans p .tau p' ∧ (flat p').Perm cs' := by
  cases h with
  | comm ch v k k' rest h1 h2 =>
    obtain ⟨p', t, e⟩ := comm_enc p rest h1
    exact ⟨p', t, e.trans h2.symm⟩

/-! ### Sequences, stability, observations -/

theorem taus_steps {p p' : (Proc H Msg)} (h : Taus p p') : Steps (flat p) (flat p') := by
  induction h with
  | refl p => exact Steps.refl _
  | head t _ ih => exact Steps.head (tau_step t rfl) ih

theorem steps_taus {cs cs' : List (Proc H Msg)} (h : Steps cs cs') :
    ∀ p, (flat p).Perm cs → ∃ p', Taus p p' ∧ (flat p').Perm cs' := by
  induction h with
  | refl cs => intro p hp; exact ⟨p, Taus.refl p, hp⟩
  | head st _ ih =>
    intro p hp
    obtain ⟨p1, t, e⟩ := step_tau (Step.perm_left hp st)
    obtain ⟨p', ts, e'⟩ := ih p1 e
    exact ⟨p', Taus.head t ts, e'⟩

theorem stable_iff (p : (Proc H Msg)) : Stable p ↔ Terminal (flat p) := by
  constructor
  · intro h cs' st
    obtain ⟨p', t, _⟩ := step_tau st
    exact h p' t
  · intro h p' t
    exact h _ (tau_step t rfl)

/-- The outputs offered by `p` are the head outputs of its components. -/
theorem obs_iff (p : (Proc H Msg)) (ch : Chan) (v : Val H Msg) :
    (∃ p', Trans p (.out ch v) p') ↔ ∃ k, Proc.out ch v k ∈ flat p := by
  constructor
  · rintro ⟨p', t⟩
    obtain ⟨k, rest, h1, _⟩ := out_dec t ch v rfl
    exact ⟨k, h1.symm.subset (by simp)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨r, hr⟩ := perm_of_mem hk
    obtain ⟨p', t, _⟩ := out_enc p r hr
    exact ⟨p', t⟩

/-! ### The network as a single process -/

/-- `⟦G, M, L⟧` as one process; the restriction of the internal channels is `RTrans`. -/
def netProc (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) : (Proc H Msg) := parAll (network G M L)

theorem flatMap_flat_id : ∀ l : List (Proc H Msg), (∀ p ∈ l, flat p = [p]) → l.flatMap flat = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x (by simp), flatMap_flat_id xs (fun p hp => h p (by simp [hp]))]
    rfl

theorem flat_sendAll (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) :
    ∀ (us : List Nat) (k : (Proc H Msg)), flat k = [k] →
      flat (sendAll G M t v h us k) = [sendAll G M t v h us k]
  | [], _, hk => hk
  | _ :: _, _, _ => rfl

theorem flat_recvAll (t v : Nat) :
    ∀ (us : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)), (∀ a, flat (K a) = [K a]) →
      flat (recvAll t v us acc K) = [recvAll t v us acc K]
  | [], acc, _, hK => hK acc
  | _ :: _, _, _, _ => rfl

theorem flat_vert (G : Graph XV XE) (M : Model XV XE H Msg A) (k t v : Nat) (h : H) :
    flat (vert G M (k + 1) t v h) = [vert G M (k + 1) t v h] := by
  unfold vert
  apply flat_sendAll
  apply flat_recvAll
  intro a
  by_cases hk : k = 0 <;> simp [hk, flat]

theorem flat_ctrl (G : Graph XV XE) (hn : 0 < G.n) (r t : Nat) :
    flat (ctrl (H := H) (Msg := Msg) G (r + 1) t) = [ctrl (H := H) (Msg := Msg) G (r + 1) t] := by
  unfold ctrl
  have : ∃ x xs, G.verts = x :: xs := by
    unfold Graph.verts
    cases hv : G.n with
    | zero => omega
    | succ m => exact ⟨_, _, List.range_succ_eq_map⟩
  obtain ⟨x, xs, hx⟩ := this
  rw [hx]
  rfl

theorem netProc_flat (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L) :
    flat (netProc G M L) = network G M L := by
  unfold netProc
  rw [flat_parAll]
  apply flatMap_flat_id
  intro p hp
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  simp only [network, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with (⟨v, _, rfl⟩ | ⟨i, _, e, _, rfl⟩) | rfl
  · exact flat_vert G M k 1 v _
  · rfl
  · exact flat_ctrl G hG.pos k 1

/-- No infinite sequence of internal transitions (termination, in the transition system). -/
theorem network_lts_terminates (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L) :
    ¬ ∃ f : Nat → (Proc H Msg), f 0 = netProc G M L ∧ ∀ n, Trans (f n) .tau (f (n + 1)) := by
  rintro ⟨f, h0, h⟩
  refine network_terminates G M L ⟨fun n => flat (f n), ?_, fun n => tau_step (h n) rfl⟩
  show flat (f 0) = _
  rw [h0, netProc_flat G M L hG hL]

/-- Corollary `cor:obs`: every stable process reachable from the network by internal
transitions offers, through the restriction, exactly the outputs `(o_w, h_w^{(L)})`. -/
theorem network_yields (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {p : (Proc H Msg)} (hs : Taus (netProc G M L) p) (hst : Stable p) (ch : Chan) (v : Val H Msg) :
    (∃ p', RTrans p (.out ch v) p') ↔ ∃ w, w < G.n ∧ ch = Chan.o w ∧ v = .st (hid G M L w) := by
  have hsteps : Steps (network G M L) (flat p) := by
    have := taus_steps hs
    rwa [netProc_flat G M L hG hL] at this
  obtain ⟨hall, hmem⟩ := network_correct G M L hG hL hsteps ((stable_iff p).mp hst)
  constructor
  · rintro ⟨p', t, _⟩
    obtain ⟨k, hk⟩ := (obs_iff p ch v).mp ⟨p', t⟩
    rcases hall _ hk with h | ⟨w, hw, h⟩
    · cases h
    · injection h with h1 h2 _
      exact ⟨w, hw, h1, h2⟩
  · rintro ⟨w, hw, rfl, rfl⟩
    obtain ⟨p', t⟩ := (obs_iff p (Chan.o w) (.st (hid G M L w))).mpr ⟨_, hmem w hw⟩
    exact ⟨p', t, rfl⟩

/-- Without the restriction a stable reachable process offers the same outputs:
no internal output is pending. -/
theorem network_yields_unrestricted (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty)
    (hL : 1 ≤ L) {p : (Proc H Msg)} (hs : Taus (netProc G M L) p) (hst : Stable p)
    (ch : Chan) (v : Val H Msg) :
    (∃ p', Trans p (.out ch v) p') ↔ ∃ w, w < G.n ∧ ch = Chan.o w ∧ v = .st (hid G M L w) := by
  rw [← network_yields G M L hG hL hs hst ch v]
  constructor
  · rintro ⟨p', t⟩
    have hsteps : Steps (network G M L) (flat p) := by
      have := taus_steps hs
      rwa [netProc_flat G M L hG hL] at this
    obtain ⟨hall, _⟩ := network_correct G M L hG hL hsteps ((stable_iff p).mp hst)
    obtain ⟨k, hk⟩ := (obs_iff p ch v).mp ⟨p', t⟩
    rcases hall _ hk with h | ⟨w, _, h⟩
    · cases h
    · injection h with h1 _ _
      subst h1
      exact ⟨p', t, rfl⟩
  · rintro ⟨p', t, _⟩
    exact ⟨p', t⟩

/-- The observable result does not depend on how the neighbourhoods are enumerated:
if aggregation is permutation-invariant and `G'` presents the same attributed graph as
`G` with the neighbour lists permuted, the network generated from `G'` yields the MPNN
states of `G`. -/
theorem network_yields_enum (G G' : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat)
    (hG' : G'.WfNonempty) (hL : 1 ≤ L) (hM : M.PermInv) (hn' : G.n = G'.n)
    (hn : ∀ v, (G.nbrs v).Perm (G'.nbrs v)) (hv : G.vattr = G'.vattr)
    (he : G.eattr = G'.eattr)
    {p : (Proc H Msg)} (hs : Taus (netProc G' M L) p) (hst : Stable p) (ch : Chan)
    (v : Val H Msg) :
    (∃ p', RTrans p (.out ch v) p') ↔ ∃ w, w < G.n ∧ ch = Chan.o w ∧ v = .st (hid G M L w) := by
  rw [network_yields G' M L hG' hL hs hst ch v, hn']
  simp only [hid_perm G G' M hM hn hv he]

/-- Locality transfers to the encoding: the value the network of `G` offers on `o_v`
is determined by the radius-`L` neighbourhood of `v`. -/
theorem network_yields_local (G G' : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat)
    (hG : G.WfNonempty) (hL : 1 ≤ L) {v : Nat} (hloc : LocalEq G G' L v)
    {p : (Proc H Msg)} (hs : Taus (netProc G M L) p) (hst : Stable p)
    {x : Val H Msg} (hx : ∃ p', RTrans p (.out (Chan.o v) x) p') :
    x = .st (hid G' M L v) := by
  obtain ⟨w, _, hw, hxw⟩ := (network_yields G M L hG hL hs hst (Chan.o v) x).mp hx
  injection hw with hw
  subst hw
  rw [hxw, hid_local G G' M L v hloc]

end Mpnn
