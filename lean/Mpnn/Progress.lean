import Mpnn.Rank
/-!
# Progress: a stuck reachable configuration has no internal communication left

Main results (for `G.WfNonempty`, `1 ≤ L`):
* `Prog`: invariant of reachable configurations (uniform, no duplicate pending channels,
  rank-ordered program order, every pending send/receive has a partner somewhere, no
  receive on `o`);
* `prog_steps`: `Prog` is preserved by every sequence of steps from the network;
* `progress`: in a `Prog` configuration without any enabled step, every component has
  no internal prefix left;
* `network_deadlock_free`: the same for every `Steps`-reachable terminal configuration
  of the generated network.  With `network_terminates` this says: every schedule ends,
  and it ends with only final outputs on the free channels `o v` pending.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-! ### Regular terms -/

def Proc.Reg : (Proc H Msg) → Prop
  | .nil        => True
  | .out ch _ k => (∀ w, ch = Chan.o w → k = Proc.nil) ∧ k.Reg
  | .inp _ k    => (∀ x, (k x).Reg) ∧ (∀ x, (k x).outs = (k .unit).outs) ∧
                   (∀ x, (k x).ins = (k .unit).ins) ∧ (∀ x, (k x).seq = (k .unit).seq)
  | .par p q    => p.Reg ∧ q.Reg

theorem reg_sendAll (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) :
    ∀ (ns : List Nat) (K : (Proc H Msg)), K.Reg → (sendAll G M t v h ns K).Reg
  | [], K, hK => by simpa [sendAll] using hK
  | u :: us, K, hK => by simp [sendAll, Proc.Reg, reg_sendAll G M t v h us K hK]

theorem reg_recvAll (t v : Nat) :
    ∀ (ns : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)), (∀ a, (K a).Reg) →
      (∀ a, (K a).outs = (K []).outs) → (∀ a, (K a).ins = (K []).ins) →
      (∀ a, (K a).seq = (K []).seq) → (recvAll t v ns acc K).Reg
  | [], acc, K, hr, _, _, _ => by simpa [recvAll] using hr acc
  | u :: us, acc, K, hr, ho, hi, hq => by
    simp only [recvAll, Proc.Reg]
    refine ⟨fun x => reg_recvAll t v us _ K hr ho hi hq, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · simp only [recvAll_outs t v _ us _ K ho]
    · simp only [recvAll_ins t v _ us _ K hi]
    · simp only [recvAll_seq t v _ us _ K hq]

theorem reg_vert (G : Graph XV XE) (M : Model XV XE H Msg A) : ∀ k t v h, (vert G M k t v h).Reg
  | 0, t, v, h => by simp [vert, Proc.Reg]
  | k + 1, t, v, h => by
    simp only [vert]
    apply reg_sendAll
    refine reg_recvAll t v _ [] _ ?_ ?_ ?_ ?_
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.Reg]
      · simp [hk, Proc.Reg, reg_vert G M k (t + 1) v]
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.outs]
      · simp [hk, Proc.outs, vert_outs]
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.ins]
      · simp [hk, Proc.ins, vert_ins]
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.seq, Chan.internal]
      · simp [hk, Proc.seq, Chan.internal, vert_seq]

theorem reg_ackAll (t : Nat) : ∀ (vs : List Nat) (K : (Proc H Msg)), K.Reg → (ackAll t vs K).Reg
  | [], K, h => by simpa [ackAll] using h
  | v :: vs, K, h => by simp [ackAll, Proc.Reg, reg_ackAll t vs K h]

theorem reg_parAll : ∀ l : List (Proc H Msg), (∀ p ∈ l, p.Reg) → (parAll l).Reg
  | [], _ => by simp [parAll, Proc.Reg]
  | p :: ps, h => by
    simp only [parAll, Proc.Reg]
    exact ⟨h p (by simp), reg_parAll ps (fun q hq => h q (by simp [hq]))⟩

theorem reg_ctrl (G : Graph XV XE) : ∀ r t, (ctrl (H := H) (Msg := Msg) G r t).Reg
  | 0, t => by simp [ctrl, Proc.Reg]
  | r + 1, t => by
    simp only [ctrl]
    apply reg_ackAll
    by_cases hr : r = 0
    · simp [hr, Proc.Reg]
    · simp only [hr, ite_false]
      apply reg_parAll
      intro p hp
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨v, _, rfl⟩ | rfl
      · simp [Proc.Reg]
      · exact reg_ctrl G r (t + 1)

theorem reg_relay (t u v : Nat) : (relay (H := H) (Msg := Msg) t u v).Reg := by
  simp [relay, Proc.Reg, Proc.outs, Proc.ins, Proc.seq, Chan.internal]

/-! ### Non-`par` heads -/

theorem isPar_vert (G : Graph XV XE) (M : Model XV XE H Msg A) (k t v : Nat) (h : H) : (vert G M (k + 1) t v h).isPar = false := by
  simp only [vert]
  have h1 : ∀ ns K, K.isPar = false → (sendAll G M t v h ns K).isPar = false := by
    intro ns K hK
    cases ns with
    | nil => simpa [sendAll] using hK
    | cons u us => simp [sendAll, Proc.isPar]
  have h2 : ∀ ns acc (K : List Msg → (Proc H Msg)), (∀ a, (K a).isPar = false) →
      (recvAll t v ns acc K).isPar = false := by
    intro ns acc K hK
    cases ns with
    | nil => simpa [recvAll] using hK acc
    | cons u us => simp [recvAll, Proc.isPar]
  apply h1; apply h2
  intro a
  by_cases hk : k = 0 <;> simp [hk, Proc.isPar]

theorem isPar_ctrl (G : Graph XV XE) (hn : 0 < G.n) (r t : Nat) : (ctrl (H := H) (Msg := Msg) G (r + 1) t).isPar = false := by
  simp only [ctrl]
  have hne : G.verts ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [Graph.verts] at this; omega
  generalize G.verts = vs at hne
  cases vs with
  | nil => exact absurd rfl hne
  | cons v vs => simp [ackAll, Proc.isPar]

/-! ### `flat` preserves the invariants -/

theorem flat_reg : ∀ p : (Proc H Msg), p.Reg → ∀ q ∈ flat p, q.Reg := by
  intro p; induction p with
  | nil => simp [flat]
  | out ch v k ih => intro h q hq; simp [flat] at hq; subst hq; exact h
  | inp ch k ih => intro h q hq; simp [flat] at hq; subst hq; exact h
  | par p q ihp ihq =>
    intro h r hr
    simp only [flat, List.mem_append] at hr
    simp only [Proc.Reg] at h
    rcases hr with hr | hr
    · exact ihp h.1 r hr
    · exact ihq h.2 r hr

theorem flat_nopar : ∀ p : (Proc H Msg), ∀ q ∈ flat p, q.isPar = false := by
  intro p; induction p with
  | nil => simp [flat]
  | out ch v k ih => intro q hq; simp [flat] at hq; subst hq; rfl
  | inp ch k ih => intro q hq; simp [flat] at hq; subst hq; rfl
  | par p q ihp ihq =>
    intro r hr
    simp only [flat, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ihp r hr
    · exact ihq r hr

theorem flat_seq_sub : ∀ p : (Proc H Msg), ∀ q ∈ flat p, List.Sublist q.seq p.seq := by
  intro p; induction p with
  | nil => simp [flat]
  | out ch v k ih => intro q hq; simp [flat] at hq; subst hq; exact List.Sublist.refl _
  | inp ch k ih => intro q hq; simp [flat] at hq; subst hq; exact List.Sublist.refl _
  | par p q ihp ihq =>
    intro r hr
    simp only [flat, List.mem_append] at hr
    simp only [Proc.seq]
    rcases hr with hr | hr
    · exact (ihp r hr).trans (List.sublist_append_left _ _)
    · exact (ihq r hr).trans (List.sublist_append_right _ _)

/-! ### Channels and `seq` -/

theorem outs_seq : ∀ (p : (Proc H Msg)) (z : Chan), z ∈ p.outs → z.internal = true → z ∈ p.seq := by
  intro p; induction p with
  | nil => intro z h; simp [Proc.outs] at h
  | out ch v k ih =>
    intro z h hz
    simp only [Proc.outs, List.mem_cons] at h
    simp only [Proc.seq]
    rcases h with rfl | h
    · simp [hz]
    · have := ih z h hz
      split <;> simp [this]
  | inp ch k ih =>
    intro z h hz
    simp only [Proc.outs] at h
    simp only [Proc.seq]
    exact List.mem_cons_of_mem _ (ih .unit z h hz)
  | par p q ihp ihq =>
    intro z h hz
    simp only [Proc.outs, List.mem_append] at h
    simp only [Proc.seq, List.mem_append]
    rcases h with h | h
    · exact Or.inl (ihp z h hz)
    · exact Or.inr (ihq z h hz)

theorem ins_seq : ∀ (p : (Proc H Msg)) (z : Chan), z ∈ p.ins → z.internal = true → z ∈ p.seq := by
  intro p; induction p with
  | nil => intro z h; simp [Proc.ins] at h
  | out ch v k ih =>
    intro z h hz
    simp only [Proc.ins] at h
    simp only [Proc.seq]
    have := ih z h hz
    split <;> simp [this]
  | inp ch k ih =>
    intro z h hz
    simp only [Proc.ins, List.mem_cons] at h
    simp only [Proc.seq, List.mem_cons]
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (ih .unit z h hz)
  | par p q ihp ihq =>
    intro z h hz
    simp only [Proc.ins, List.mem_append] at h
    simp only [Proc.seq, List.mem_append]
    rcases h with h | h
    · exact Or.inl (ihp z h hz)
    · exact Or.inr (ihq z h hz)

/-- A matching output/input pair among the components yields a step. -/
theorem exists_step {cs : List (Proc H Msg)} {ch : Chan} {v : Val H Msg} {p : (Proc H Msg)} {k : Val H Msg → (Proc H Msg)}
    (h1 : Proc.out ch v p ∈ cs) (h2 : Proc.inp ch k ∈ cs) : ∃ cs', Step cs cs' := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp h1
  have h2' : Proc.inp ch k ∈ s ++ t := by
    simp only [List.mem_append, List.mem_cons] at h2 ⊢
    rcases h2 with h2 | h2 | h2
    · exact Or.inl h2
    · exact absurd h2 (by simp)
    · exact Or.inr h2
  obtain ⟨s', t', e⟩ := List.mem_iff_append.mp h2'
  refine ⟨(s' ++ t') ++ flat p ++ flat (k v), Step.comm ch v p k (s' ++ t') ?_ (List.Perm.refl _)⟩
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  rw [e]
  exact List.perm_middle

/-! ### The progress invariant -/

def Prog (G : Graph XV XE) (N : Nat) (cs : List (Proc H Msg)) : Prop :=
  Good cs ∧
  (∀ p ∈ cs, p.Reg ∧ p.isPar = false ∧ p.seq.Pairwise (RL G N)) ∧
  (∀ ch : Chan, ch.internal = true → (ch ∈ cs.flatMap Proc.outs ↔ ch ∈ cs.flatMap Proc.ins)) ∧
  (∀ w, Chan.o w ∉ cs.flatMap Proc.ins)

theorem prog_step {G : Graph XV XE} {N : Nat} {cs cs' : List (Proc H Msg)} (hp : Prog G N cs) (hs : Step cs cs') :
    Prog G N cs' := by
  obtain ⟨hg, hc, hm, ho⟩ := hp
  have hg' := good_step hg hs
  obtain ⟨ch, p1, p2, _⟩ := step_perm hs hg.1
  have hnd1 := (List.nodup_cons.mp (p1.nodup_iff.mp hg.2.1)).1
  have hnd2 := (List.nodup_cons.mp (p2.nodup_iff.mp hg.2.2)).1
  refine ⟨hg', ?_, ?_, ?_⟩
  · cases hs with
    | comm ch0 v p k rest h1 h2 =>
      intro q hq
      have hq' := h2.mem_iff.mp hq
      simp only [List.mem_append] at hq'
      have hc1 : ∀ r ∈ (Proc.out ch0 v p :: Proc.inp ch0 k :: rest),
          r.Reg ∧ r.isPar = false ∧ r.seq.Pairwise (RL G N) :=
        fun r hr => hc r (h1.mem_iff.mpr hr)
      obtain ⟨hpR, -, hpS⟩ := hc1 (Proc.out ch0 v p) (by simp)
      obtain ⟨hkR, -, hkS⟩ := hc1 (Proc.inp ch0 k) (by simp)
      have hpR' : p.Reg := by simp only [Proc.Reg] at hpR; exact hpR.2
      have hkR1 : ∀ x, (k x).Reg := by simp only [Proc.Reg] at hkR; exact hkR.1
      have hkR4 : ∀ x, (k x).seq = (k .unit).seq := by simp only [Proc.Reg] at hkR; exact hkR.2.2.2
      have hpsub : List.Sublist p.seq (Proc.out ch0 v p).seq := by
        simp only [Proc.seq]; split <;> simp
      have hksub : List.Sublist (k v).seq (Proc.inp ch0 k).seq := by
        simp only [Proc.seq]; rw [hkR4 v]; exact List.sublist_cons_self _ _
      rcases hq' with (hq' | hq') | hq'
      · exact hc q (h1.mem_iff.mpr (by simp [hq']))
      · exact ⟨flat_reg p hpR' q hq', flat_nopar p q hq',
          List.Pairwise.sublist ((flat_seq_sub p q hq').trans hpsub) hpS⟩
      · exact ⟨flat_reg _ (hkR1 v) q hq', flat_nopar _ q hq',
          List.Pairwise.sublist ((flat_seq_sub _ q hq').trans hksub) hkS⟩
  · intro z hz
    constructor
    · intro h
      have h' := p1.mem_iff.mpr (List.mem_cons_of_mem _ h)
      have h'' := p2.mem_iff.mp ((hm z hz).mp h')
      rcases List.mem_cons.mp h'' with rfl | h3
      · exact absurd h hnd1
      · exact h3
    · intro h
      have h' := p2.mem_iff.mpr (List.mem_cons_of_mem _ h)
      have h'' := p1.mem_iff.mp ((hm z hz).mpr h')
      rcases List.mem_cons.mp h'' with rfl | h3
      · exact absurd h hnd2
      · exact h3
  · intro w h
    exact ho w (p2.mem_iff.mpr (List.mem_cons_of_mem _ h))

theorem prog_steps {G : Graph XV XE} {N : Nat} {cs cs' : List (Proc H Msg)} (hs : Steps cs cs') (hp : Prog G N cs) :
    Prog G N cs' := by
  induction hs with
  | refl => exact hp
  | head h _ ih => exact ih (prog_step hp h)

/-! ### Progress -/

theorem progress {G : Graph XV XE} {N : Nat} {cs : List (Proc H Msg)} (hP : Prog G N cs) (hT : Terminal cs) :
    ∀ p ∈ cs, p.seq = [] := by
  obtain ⟨hg, hc, hm, ho⟩ := hP
  have key : ∀ m : Nat, ∀ A ∈ cs, ∀ ch : Chan,
      ((∃ v p, A = Proc.out ch v p ∧ ch.internal = true) ∨ (∃ k, A = Proc.inp ch k)) →
      ch.rk G N = m → False := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro A hA ch hhead hrk
      rcases hhead with ⟨v, p, rfl, hint⟩ | ⟨k, rfl⟩
      · -- head is an output on an internal channel: look for its receiver
        have hmem : ch ∈ cs.flatMap Proc.outs :=
          List.mem_flatMap.mpr ⟨_, hA, by simp [Proc.outs]⟩
        obtain ⟨B, hB, hchB⟩ := List.mem_flatMap.mp ((hm ch hint).mp hmem)
        obtain ⟨hBR, hBP, hBS⟩ := hc B hB
        cases B with
        | nil => simp [Proc.ins] at hchB
        | par a b => simp [Proc.isPar] at hBP
        | out ch' w k' =>
          simp only [Proc.ins] at hchB
          by_cases hc' : ch'.internal = true
          · have hsub := ins_seq k' ch hchB hint
            have hseq : (Proc.out ch' w k').seq = ch' :: k'.seq := by simp [Proc.seq, hc']
            rw [hseq] at hBS
            have hlt := (List.pairwise_cons.mp hBS).1 ch hsub
            unfold RL at hlt
            exact ih (ch'.rk G N) (by omega) (Proc.out ch' w k') hB ch'
              (Or.inl ⟨w, k', rfl, hc'⟩) rfl
          · have hk' : ∀ w', ch' = Chan.o w' → k' = Proc.nil := by
              simpa [Proc.Reg] using hBR.1
            obtain ⟨w', rfl⟩ : ∃ w', ch' = Chan.o w' := by
              cases ch' <;> simp_all [Chan.internal]
            have := hk' w' rfl
            subst this
            simp [Proc.ins] at hchB
        | inp ch' k' =>
          simp only [Proc.ins, List.mem_cons] at hchB
          rcases hchB with h | hchB
          · subst h
            obtain ⟨cs', hcs'⟩ := exists_step hA hB
            exact hT cs' hcs'
          · have hsub := ins_seq (k' .unit) ch hchB hint
            have hseq : (Proc.inp ch' k').seq = ch' :: (k' .unit).seq := rfl
            rw [hseq] at hBS
            have hlt := (List.pairwise_cons.mp hBS).1 ch hsub
            unfold RL at hlt
            exact ih (ch'.rk G N) (by omega) (Proc.inp ch' k') hB ch' (Or.inr ⟨k', rfl⟩) rfl
      · -- head is an input: look for its sender
        by_cases hint : ch.internal = true
        · have hmem : ch ∈ cs.flatMap Proc.ins :=
            List.mem_flatMap.mpr ⟨_, hA, by simp [Proc.ins]⟩
          obtain ⟨B, hB, hchB⟩ := List.mem_flatMap.mp ((hm ch hint).mpr hmem)
          obtain ⟨hBR, hBP, hBS⟩ := hc B hB
          cases B with
          | nil => simp [Proc.outs] at hchB
          | par a b => simp [Proc.isPar] at hBP
          | out ch' w k' =>
            simp only [Proc.outs, List.mem_cons] at hchB
            rcases hchB with h | hchB
            · subst h
              obtain ⟨cs', hcs'⟩ := exists_step hB hA
              exact hT cs' hcs'
            · by_cases hc' : ch'.internal = true
              · have hsub := outs_seq k' ch hchB hint
                have hseq : (Proc.out ch' w k').seq = ch' :: k'.seq := by simp [Proc.seq, hc']
                rw [hseq] at hBS
                have hlt := (List.pairwise_cons.mp hBS).1 ch hsub
                unfold RL at hlt
                exact ih (ch'.rk G N) (by omega) (Proc.out ch' w k') hB ch'
                  (Or.inl ⟨w, k', rfl, hc'⟩) rfl
              · have hk' : ∀ w', ch' = Chan.o w' → k' = Proc.nil := by
                  simpa [Proc.Reg] using hBR.1
                obtain ⟨w', rfl⟩ : ∃ w', ch' = Chan.o w' := by
                  cases ch' <;> simp_all [Chan.internal]
                have := hk' w' rfl
                subst this
                simp [Proc.outs] at hchB
          | inp ch' k' =>
            simp only [Proc.outs] at hchB
            have hsub := outs_seq (k' .unit) ch hchB hint
            have hseq : (Proc.inp ch' k').seq = ch' :: (k' .unit).seq := rfl
            rw [hseq] at hBS
            have hlt := (List.pairwise_cons.mp hBS).1 ch hsub
            unfold RL at hlt
            exact ih (ch'.rk G N) (by omega) (Proc.inp ch' k') hB ch' (Or.inr ⟨k', rfl⟩) rfl
        · -- an input on `o` cannot occur
          obtain ⟨w, rfl⟩ : ∃ w, ch = Chan.o w := by
            cases ch <;> simp_all [Chan.internal]
          exact ho w (List.mem_flatMap.mpr ⟨_, hA, by simp [Proc.ins]⟩)
  intro p hp
  refine Classical.byContradiction fun hne => ?_
  cases p with
  | nil => simp [Proc.seq] at hne
  | par a b => have := (hc _ hp).2.1; simp [Proc.isPar] at this
  | inp ch k => exact key _ _ hp ch (Or.inr ⟨k, rfl⟩) rfl
  | out ch v k =>
    by_cases hint : ch.internal = true
    · exact key _ _ hp ch (Or.inl ⟨v, k, rfl, hint⟩) rfl
    · obtain ⟨w, rfl⟩ : ∃ w, ch = Chan.o w := by
        cases ch <;> simp_all [Chan.internal]
      have hk : k = Proc.nil := by
        have := (hc _ hp).1
        simp only [Proc.Reg] at this
        exact this.1 w rfl
      subst hk
      simp [Proc.seq, Chan.internal] at hne

/-! ### The generated network -/

theorem network_prog (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L) :
    Prog G G.n (network G M L) := by
  refine ⟨network_good G M L hG.toWf, ?_, ?_, ?_⟩
  · intro p hp
    simp only [network, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hp
    rcases hp with (⟨v, hv, rfl⟩ | ⟨i, _, e, he, rfl⟩) | rfl
    · have hv' : v < G.n := by simpa [Graph.verts] using hv
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      refine ⟨reg_vert G M _ _ _ _, isPar_vert G M _ _ _ _, ?_⟩
      rw [vert_seq]
      exact vertSeq_pw G v G.n hv' (hG.nodup v) (nbrs_length_le hG.toWf v) _ _
    · obtain ⟨a, b⟩ := e
      have hb := ((mem_edges G a b).mp he)
      have hbd := tie_lt hG.toWf hb.2
      refine ⟨reg_relay _ _ _, rfl, ?_⟩
      have hrs : (relay (H := H) (Msg := Msg) (i + 1) a b).seq = [Chan.c (i + 1) a b, Chan.d (i + 1) a b] := by
        simp [relay, Proc.seq, Chan.internal]
      rw [hrs, List.pairwise_cons]
      refine ⟨?_, List.pairwise_singleton _ _⟩
      intro z hz
      simp only [List.mem_singleton] at hz
      subst hz
      exact rl_of_tk (by simp only [tk_c, tk_d]; omega) hbd
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      refine ⟨reg_ctrl G _ _, isPar_ctrl G hG.pos _ _, ?_⟩
      rw [ctrl_seq]
      exact ctrlSeq_pw G _ _
  · intro ch hch
    rw [network_outs, network_ins]
    exact network_matched G hG.toWf L ch (by intro w h; subst h; simp [Chan.internal] at hch)
  · intro w
    rw [network_ins]
    exact not_mem_netIns_o G L w

/-- **Deadlock-freedom.** A reachable configuration of the generated network with no
enabled step has no internal communication left: only final outputs on the free
channels `o v` remain pending. -/
theorem network_deadlock_free (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {cs : List (Proc H Msg)} (hs : Steps (network G M L) cs) (ht : Terminal cs) :
    (∀ p ∈ cs, p.seq = []) ∧ cs.flatMap Proc.ins = [] ∧
      ∀ ch ∈ cs.flatMap Proc.outs, ∃ w, ch = Chan.o w := by
  have hP := prog_steps hs (network_prog G M L hG hL)
  have hseq := progress hP ht
  refine ⟨hseq, ?_, ?_⟩
  · rcases hl : cs.flatMap Proc.ins with _ | ⟨z, zs⟩
    · rfl
    exfalso
    have hz : z ∈ cs.flatMap Proc.ins := by rw [hl]; simp
    obtain ⟨p, hp, hzp⟩ := List.mem_flatMap.mp hz
    by_cases hint : z.internal = true
    · have := ins_seq p z hzp hint
      rw [hseq p hp] at this; simp at this
    · obtain ⟨w, rfl⟩ : ∃ w, z = Chan.o w := by cases z <;> simp_all [Chan.internal]
      exact hP.2.2.2 w hz
  · intro ch hch
    obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp hch
    by_cases hint : ch.internal = true
    · have := outs_seq p ch hcp hint
      rw [hseq p hp] at this; simp at this
    · obtain ⟨w, rfl⟩ : ∃ w, ch = Chan.o w := by cases ch <;> simp_all [Chan.internal]
      exact ⟨w, rfl⟩

end Mpnn
