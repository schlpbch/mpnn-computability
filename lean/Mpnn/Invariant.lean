import Mpnn.Matched
/-!
# The channel-use invariant is preserved by every τ-step

`Proc.Unif p` says that the channels of every continuation of `p` do not depend on the
received value (no channel mobility). The generated network is uniform
(`network_unif`). For uniform configurations a step removes exactly one channel from
both the output list and the input list (`step_perm`), hence:

* `good_step`: duplicate-freeness of outputs and inputs is preserved by `Step`;
* `reachable_good`: it holds in every configuration reachable from the network;
* `no_infinite`: every execution of a uniform configuration terminates, under *any*
  schedule, because the number of pending output prefixes drops by one at each step.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

def Proc.Unif : (Proc H Msg) → Prop
  | .nil        => True
  | .out _ _ k  => k.Unif
  | .inp _ k    => (∀ x, (k x).Unif) ∧ (∀ x, (k x).outs = (k .unit).outs) ∧
                   (∀ x, (k x).ins = (k .unit).ins)
  | .par p q    => p.Unif ∧ q.Unif

/-! ### The generated network is uniform -/

theorem unif_sendAll (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) :
    ∀ (ns : List Nat) (K : (Proc H Msg)), K.Unif → (sendAll G M t v h ns K).Unif
  | [], K, hK => by simpa [sendAll] using hK
  | u :: us, K, hK => by simp [sendAll, Proc.Unif, unif_sendAll G M t v h us K hK]

theorem unif_recvAll (t v : Nat) (X Y : List Chan) :
    ∀ (ns : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)), (∀ a, (K a).Unif) →
      (∀ a, (K a).outs = X) → (∀ a, (K a).ins = Y) → (recvAll t v ns acc K).Unif
  | [], acc, K, hu, _, _ => by simpa [recvAll] using hu acc
  | u :: us, acc, K, hu, ho, hi => by
    simp only [recvAll, Proc.Unif]
    refine ⟨fun x => unif_recvAll t v X Y us _ K hu ho hi, fun x => ?_, fun x => ?_⟩
    · simp only [recvAll_outs t v X us _ K ho]
    · simp only [recvAll_ins t v Y us _ K hi]

theorem unif_vert (G : Graph XV XE) (M : Model XV XE H Msg A) : ∀ k t v h, (vert G M k t v h).Unif
  | 0, t, v, h => by simp [vert, Proc.Unif]
  | k + 1, t, v, h => by
    simp only [vert]
    apply unif_sendAll
    refine unif_recvAll t v
      (Proc.outs ((fun msgs => if k = 0 then Proc.out (Chan.q t v) .unit (Proc.out (Chan.o v) (.st (M.φ t h (M.agg t msgs))) Proc.nil)
        else Proc.out (Chan.q t v) .unit (Proc.inp (Chan.g t v) fun _ => vert G M k (t + 1) v (M.φ t h (M.agg t msgs)))) []))
      (Proc.ins ((fun msgs => if k = 0 then Proc.out (Chan.q t v) .unit (Proc.out (Chan.o v) (.st (M.φ t h (M.agg t msgs))) Proc.nil)
        else Proc.out (Chan.q t v) .unit (Proc.inp (Chan.g t v) fun _ => vert G M k (t + 1) v (M.φ t h (M.agg t msgs)))) []))
      _ [] _ ?_ ?_ ?_
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.Unif]
      · simp [hk, Proc.Unif, unif_vert G M k (t + 1) v]
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.outs]
      · simp [hk, Proc.outs, vert_outs]
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.ins]
      · simp [hk, Proc.ins, vert_ins]

theorem unif_ackAll (t : Nat) : ∀ (vs : List Nat) (K : (Proc H Msg)), K.Unif → (ackAll t vs K).Unif
  | [], K, h => by simpa [ackAll] using h
  | v :: vs, K, h => by simp [ackAll, Proc.Unif, unif_ackAll t vs K h]

theorem unif_parAll : ∀ l : List (Proc H Msg), (∀ p ∈ l, p.Unif) → (parAll l).Unif
  | [], _ => by simp [parAll, Proc.Unif]
  | p :: ps, h => by
    simp only [parAll, Proc.Unif]
    exact ⟨h p (by simp), unif_parAll ps (fun q hq => h q (by simp [hq]))⟩

theorem unif_ctrl (G : Graph XV XE) : ∀ r t, (ctrl (H := H) (Msg := Msg) G r t).Unif
  | 0, t => by simp [ctrl, Proc.Unif]
  | r + 1, t => by
    simp only [ctrl]
    apply unif_ackAll
    by_cases hr : r = 0
    · simp [hr, Proc.Unif]
    · simp only [hr, ite_false]
      apply unif_parAll
      intro p hp
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨v, _, rfl⟩ | rfl
      · simp [Proc.Unif]
      · exact unif_ctrl G r (t + 1)

theorem unif_relay (t u v : Nat) : (relay (H := H) (Msg := Msg) t u v).Unif := by
  simp [relay, Proc.Unif, Proc.outs, Proc.ins]

def CfgUnif (cs : List (Proc H Msg)) : Prop := ∀ p ∈ cs, p.Unif

theorem network_unif (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) : CfgUnif (network G M L) := by
  intro p hp
  simp only [network, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with (⟨v, _, rfl⟩ | ⟨i, _, e, _, rfl⟩) | rfl
  · exact unif_vert G M L 1 v _
  · exact unif_relay _ _ _
  · exact unif_ctrl G L 1

/-! ### `flat` -/

theorem flat_outs : ∀ p : (Proc H Msg), (flat p).flatMap Proc.outs = p.outs := by
  intro p; induction p <;> simp [flat, Proc.outs, *]

theorem flat_ins : ∀ p : (Proc H Msg), (flat p).flatMap Proc.ins = p.ins := by
  intro p; induction p <;> simp [flat, Proc.ins, *]

theorem flat_unif : ∀ p : (Proc H Msg), p.Unif → ∀ q ∈ flat p, q.Unif := by
  intro p; induction p with
  | nil => simp [flat]
  | out ch v k ih => intro h q hq; simp [flat] at hq; subst hq; exact h
  | inp ch k ih => intro h q hq; simp [flat] at hq; subst hq; exact h
  | par p q ihp ihq =>
    intro h r hr
    simp only [flat, List.mem_append] at hr
    simp only [Proc.Unif] at h
    rcases hr with hr | hr
    · exact ihp h.1 r hr
    · exact ihq h.2 r hr

/-! ### Preservation -/

def Good (cs : List (Proc H Msg)) : Prop :=
  CfgUnif cs ∧ (cs.flatMap Proc.outs).Nodup ∧ (cs.flatMap Proc.ins).Nodup

theorem step_perm {cs cs' : List (Proc H Msg)} (hs : Step cs cs') (hU : CfgUnif cs) :
    ∃ ch, (cs.flatMap Proc.outs).Perm (ch :: cs'.flatMap Proc.outs) ∧
          (cs.flatMap Proc.ins).Perm (ch :: cs'.flatMap Proc.ins) ∧ CfgUnif cs' := by
  cases hs with
  | comm ch v p k rest h1 h2 =>
    have hU1 : ∀ q ∈ (Proc.out ch v p :: Proc.inp ch k :: rest), q.Unif :=
      fun q hq => hU q (h1.mem_iff.mpr hq)
    have hp : p.Unif := by simpa [Proc.Unif] using hU1 (Proc.out ch v p) (by simp)
    obtain ⟨hk1, hk2, hk3⟩ : (∀ x, (k x).Unif) ∧ (∀ x, (k x).outs = (k .unit).outs) ∧
        (∀ x, (k x).ins = (k .unit).ins) := by
      simpa [Proc.Unif] using hU1 (Proc.inp ch k) (by simp)
    have key : ∀ P K R : List Chan, (P ++ (K ++ R)).Perm (R ++ P ++ K) := by
      intro P K R
      rw [List.perm_iff_count]; intro a
      simp [List.count_append]; omega
    refine ⟨ch, ?_, ?_, ?_⟩
    · have e1 := h1.flatMap_right Proc.outs
      have e2 := h2.flatMap_right Proc.outs
      simp only [List.flatMap_cons, List.flatMap_append, flat_outs, Proc.outs, hk2 v] at e1 e2
      refine e1.trans ?_
      refine List.Perm.trans ?_ (List.Perm.cons ch e2.symm)
      exact List.Perm.cons ch (by simpa using key _ _ _)
    · have e1 := h1.flatMap_right Proc.ins
      have e2 := h2.flatMap_right Proc.ins
      simp only [List.flatMap_cons, List.flatMap_append, flat_ins, Proc.ins, hk3 v] at e1 e2
      refine e1.trans ?_
      refine List.Perm.trans List.perm_middle ?_
      refine List.Perm.trans ?_ (List.Perm.cons ch e2.symm)
      exact List.Perm.cons ch (by simpa using key _ _ _)
    · intro q hq
      have := h2.mem_iff.mp hq
      simp only [List.mem_append] at this
      rcases this with (hq | hq) | hq
      · exact hU q (h1.mem_iff.mpr (by simp [hq]))
      · exact flat_unif p hp q hq
      · exact flat_unif _ (hk1 v) q hq

theorem good_step {cs cs' : List (Proc H Msg)} (hg : Good cs) (hs : Step cs cs') : Good cs' := by
  obtain ⟨ch, p1, p2, hU'⟩ := step_perm hs hg.1
  exact ⟨hU', (List.nodup_cons.mp (p1.nodup_iff.mp hg.2.1)).2,
    (List.nodup_cons.mp (p2.nodup_iff.mp hg.2.2)).2⟩

theorem good_steps {cs cs' : List (Proc H Msg)} (hs : Steps cs cs') (hg : Good cs) : Good cs' := by
  induction hs with
  | refl => exact hg
  | head h _ ih => exact ih (good_step hg h)

/-- A channel that has just fired is no longer pending anywhere. -/
theorem step_consumes {cs cs' : List (Proc H Msg)} (hg : Good cs) (hs : Step cs cs') :
    ∃ ch, ch ∈ cs.flatMap Proc.outs ∧ ch ∉ cs'.flatMap Proc.outs ∧
          ch ∈ cs.flatMap Proc.ins ∧ ch ∉ cs'.flatMap Proc.ins := by
  obtain ⟨ch, p1, p2, _⟩ := step_perm hs hg.1
  refine ⟨ch, p1.mem_iff.mpr (by simp), (List.nodup_cons.mp (p1.nodup_iff.mp hg.2.1)).1,
    p2.mem_iff.mpr (by simp), (List.nodup_cons.mp (p2.nodup_iff.mp hg.2.2)).1⟩

/-- Every step strictly decreases the number of pending output prefixes. -/
theorem step_measure {cs cs' : List (Proc H Msg)} (hU : CfgUnif cs) (hs : Step cs cs') :
    (cs'.flatMap Proc.outs).length < (cs.flatMap Proc.outs).length := by
  obtain ⟨ch, p1, _, _⟩ := step_perm hs hU
  have := p1.length_eq
  simp only [List.length_cons] at this; omega

/-- No schedule runs forever from a uniform configuration. -/
theorem no_infinite (f : Nat → List (Proc H Msg)) (h0 : CfgUnif (f 0)) :
    ¬ ∀ n, Step (f n) (f (n + 1)) := by
  intro h
  have hu : ∀ n, CfgUnif (f n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (step_perm (h n) ih).choose_spec.2.2
  have hl : ∀ n, ((f n).flatMap Proc.outs).length + n ≤ ((f 0).flatMap Proc.outs).length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := step_measure (hu n) (h n); omega
  have := hl (((f 0).flatMap Proc.outs).length + 1)
  omega

/-! ### Consequences for the generated network -/

theorem network_good (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.Wf) : Good (network G M L) :=
  ⟨network_unif G M L, network_outs_nodup G M L hG.nodupNbrs, network_ins_nodup G M L hG.nodupNbrs⟩

theorem reachable_good (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.Wf) {cs : List (Proc H Msg)}
    (h : Steps (network G M L) cs) : Good cs :=
  good_steps h (network_good G M L hG)

/-- Every schedule of the generated network terminates. -/
theorem network_terminates (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) :
    ¬ ∃ f : Nat → List (Proc H Msg), f 0 = network G M L ∧ ∀ n, Step (f n) (f (n + 1)) := by
  rintro ⟨f, h0, h⟩
  exact no_infinite f (h0 ▸ network_unif G M L) h

end Mpnn
