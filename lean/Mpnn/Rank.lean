import Mpnn.Invariant
/-!
# Ranks: program order is consistent with a global event order

Every internal channel gets a rank `tk * N + tie` (round/kind, then a vertex-id
tie-break). `Proc.seq` lists the internal channels of a term in program order. For the
generated network, `seq` is strictly increasing in rank (needs sorted neighbour lists and
`N = |V|`). This is the static ingredient of the progress (deadlock-freedom) argument.
-/
namespace Mpnn

/-- Simple graph with sorted neighbour lists and a non-empty vertex set. -/
structure Graph.Wfp (G : Graph) : Prop extends G.Wf where
  sorted : ∀ v, (G.nbrs v).Pairwise (· < ·)
  pos    : 0 < G.n

def Chan.internal : Chan → Bool
  | .o _ => false
  | _    => true

def Chan.tk : Chan → Nat
  | .c t _ _ => 4 * t
  | .d t _ _ => 4 * t + 1
  | .q t _   => 4 * t + 2
  | .g t _   => 4 * t + 3
  | .o _     => 0

theorem tk_c (t u v : Nat) : (Chan.c t u v).tk = 4 * t := rfl
theorem tk_d (t u v : Nat) : (Chan.d t u v).tk = 4 * t + 1 := rfl
theorem tk_q (t v : Nat) : (Chan.q t v).tk = 4 * t + 2 := rfl
theorem tk_g (t v : Nat) : (Chan.g t v).tk = 4 * t + 3 := rfl

def Chan.tie : Chan → Nat
  | .c _ _ b => b
  | .d _ a _ => a
  | .q _ v   => v
  | .g _ v   => v
  | .o _     => 0

def Chan.rk (N : Nat) (ch : Chan) : Nat := ch.tk * N + ch.tie

def RL (N : Nat) (a b : Chan) : Prop := a.rk N < b.rk N

theorem rl_of_tk {N : Nat} {a b : Chan} (h : a.tk < b.tk) (ht : a.tie < N) : RL N a b := by
  unfold RL Chan.rk
  have : (a.tk + 1) * N ≤ b.tk * N := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem rl_of_tie {N : Nat} {a b : Chan} (h : a.tk = b.tk) (ht : a.tie < b.tie) : RL N a b := by
  unfold RL Chan.rk; rw [h]; omega

/-! ### `seq`: internal channels in program order -/

def Proc.seq : Proc → List Chan
  | .nil        => []
  | .out ch _ k => if ch.internal then ch :: k.seq else k.seq
  | .inp ch k   => ch :: (k 0).seq
  | .par p q    => p.seq ++ q.seq

def Proc.isPar : Proc → Bool
  | .par _ _ => true
  | _        => false

def vertSeq (G : Graph) : Nat → Nat → Nat → List Chan
  | 0,     _, _ => []
  | k + 1, t, v =>
    (G.nbrs v).map (Chan.c t v) ++
      ((G.nbrs v).map (fun u => Chan.d t u v) ++
        Chan.q t v :: (if k = 0 then [] else Chan.g t v :: vertSeq G k (t + 1) v))

def ctrlSeq (G : Graph) : Nat → Nat → List Chan
  | 0,     _ => []
  | r + 1, t =>
    G.verts.map (Chan.q t) ++ (if r = 0 then [] else G.verts.map (Chan.g t) ++ ctrlSeq G r (t + 1))

theorem sendAll_seq (G : Graph) (M : Model) (t v h : Nat) :
    ∀ (ns : List Nat) (K : Proc), (sendAll G M t v h ns K).seq = ns.map (Chan.c t v) ++ K.seq
  | [], K => by simp [sendAll]
  | u :: us, K => by simp [sendAll, Proc.seq, Chan.internal, sendAll_seq G M t v h us K]

theorem recvAll_seq (t v : Nat) (Z : List Chan) :
    ∀ (ns acc : List Nat) (K : List Nat → Proc), (∀ a, (K a).seq = Z) →
      (recvAll t v ns acc K).seq = ns.map (fun u => Chan.d t u v) ++ Z
  | [], acc, K, h => by simp [recvAll, h]
  | u :: us, acc, K, h => by simp [recvAll, Proc.seq, recvAll_seq t v Z us _ K h]

theorem vert_seq (G : Graph) (M : Model) : ∀ k t v h, (vert G M k t v h).seq = vertSeq G k t v
  | 0, t, v, h => by simp [vert, vertSeq, Proc.seq]
  | k + 1, t, v, h => by
    simp only [vert]
    rw [sendAll_seq, recvAll_seq t v (Chan.q t v :: (if k = 0 then [] else Chan.g t v :: vertSeq G k (t + 1) v))]
    · simp [vertSeq]
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.seq, Chan.internal]
      · simp [hk, Proc.seq, Chan.internal, vert_seq G M k (t + 1) v]

theorem ackAll_seq (t : Nat) :
    ∀ (vs : List Nat) (K : Proc), (ackAll t vs K).seq = vs.map (Chan.q t) ++ K.seq
  | [], K => by simp [ackAll]
  | v :: vs, K => by simp [ackAll, Proc.seq, ackAll_seq t vs K]

theorem parAll_seq : ∀ l : List Proc, (parAll l).seq = l.flatMap Proc.seq
  | [] => by simp [parAll, Proc.seq]
  | p :: ps => by simp [parAll, Proc.seq, parAll_seq ps]

theorem ctrl_seq (G : Graph) : ∀ r t, (ctrl G r t).seq = ctrlSeq G r t
  | 0, t => by simp [ctrl, ctrlSeq, Proc.seq]
  | r + 1, t => by
    simp only [ctrl]
    rw [ackAll_seq]
    by_cases hr : r = 0
    · simp [hr, ctrlSeq, Proc.seq]
    · simp [hr, ctrlSeq, parAll_seq, Proc.seq, Chan.internal, List.flatMap_map, Function.comp_def,
        flatMap_singleton', ctrl_seq G r (t + 1)]

/-! ### Rank facts for the closed forms -/

theorem vertSeq_tk (G : Graph) (v : Nat) : ∀ k t b, b ∈ vertSeq G k t v → 4 * t ≤ b.tk
  | 0, t, b, h => by simp [vertSeq] at h
  | k + 1, t, b, h => by
    simp only [vertSeq, List.mem_append, List.mem_map, List.mem_cons] at h
    rcases h with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩ | rfl | h
    · simp [Chan.tk]
    · simp [Chan.tk]
    · simp [Chan.tk]
    · by_cases hk : k = 0
      · simp [hk] at h
      · simp only [hk, ite_false, List.mem_cons] at h
        rcases h with rfl | h
        · simp [Chan.tk]
        · have := vertSeq_tk G v k (t + 1) b h; omega

theorem ctrlSeq_tk (G : Graph) : ∀ r t b, b ∈ ctrlSeq G r t → 4 * t + 2 ≤ b.tk
  | 0, t, b, h => by simp [ctrlSeq] at h
  | r + 1, t, b, h => by
    simp only [ctrlSeq, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, _, rfl⟩ | h
    · simp [Chan.tk]
    · by_cases hr : r = 0
      · simp [hr] at h
      · simp only [hr, ite_false, List.mem_append, List.mem_map] at h
        rcases h with ⟨v, _, rfl⟩ | h
        · simp [Chan.tk]
        · have := ctrlSeq_tk G r (t + 1) b h; omega

theorem qrest_tk (G : Graph) (v k t : Nat) :
    ∀ b ∈ Chan.q t v :: (if k = 0 then [] else Chan.g t v :: vertSeq G k (t + 1) v),
      4 * t + 2 ≤ b.tk := by
  intro b h
  simp only [List.mem_cons] at h
  rcases h with rfl | h
  · simp [Chan.tk]
  · by_cases hk : k = 0
    · simp [hk] at h
    · simp only [hk, ite_false, List.mem_cons] at h
      rcases h with rfl | h
      · simp [Chan.tk]
      · have := vertSeq_tk G v k (t + 1) b h; omega

theorem vertSeq_pw (G : Graph) (v N : Nat) (hv : v < N) (hs : (G.nbrs v).Pairwise (· < ·))
    (hb : ∀ u ∈ G.nbrs v, u < N) : ∀ k t, (vertSeq G k t v).Pairwise (RL N)
  | 0, t => by simp [vertSeq]
  | k + 1, t => by
    have ih := vertSeq_pw G v N hv hs hb k (t + 1)
    simp only [vertSeq]
    have hA : ((G.nbrs v).map (Chan.c t v)).Pairwise (RL N) := by
      rw [List.pairwise_map]
      exact hs.imp (by intro a b h; exact rl_of_tie rfl h)
    have hB : ((G.nbrs v).map (fun u => Chan.d t u v)).Pairwise (RL N) := by
      rw [List.pairwise_map]
      exact hs.imp (by intro a b h; exact rl_of_tie rfl h)
    have hQ : (Chan.q t v :: (if k = 0 then [] else Chan.g t v :: vertSeq G k (t + 1) v)).Pairwise (RL N) := by
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro b hb'
        have := qrest_tk G v k t b (List.mem_cons_of_mem _ hb')
        by_cases hk : k = 0
        · simp [hk] at hb'
        · simp only [hk, ite_false, List.mem_cons] at hb'
          rcases hb' with rfl | hb'
          · exact rl_of_tk (by simp [Chan.tk]) hv
          · have := vertSeq_tk G v k (t + 1) b hb'
            exact rl_of_tk (by simp only [tk_c, tk_d, tk_q, tk_g]; omega) hv
      · by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ite_false]
          rw [List.pairwise_cons]
          refine ⟨?_, ih⟩
          intro b hb'
          have := vertSeq_tk G v k (t + 1) b hb'
          exact rl_of_tk (by simp only [tk_c, tk_d, tk_q, tk_g]; omega) hv
    rw [List.pairwise_append]
    refine ⟨hA, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hB, hQ, ?_⟩
      intro a ha b hb'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      have := qrest_tk G v k t b hb'
      exact rl_of_tk (by simp only [tk_c, tk_d, tk_q, tk_g]; omega) (hb u hu)
    · intro a ha b hb'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      have hu' := hb u hu
      rcases List.mem_append.mp hb' with hb' | hb'
      · obtain ⟨u', _, rfl⟩ := List.mem_map.mp hb'
        exact rl_of_tk (by simp [Chan.tk]) hu'
      · have := qrest_tk G v k t b hb'
        exact rl_of_tk (by simp only [tk_c, tk_d, tk_q, tk_g]; omega) hu'

theorem ctrlSeq_pw (G : Graph) : ∀ r t, (ctrlSeq G r t).Pairwise (RL G.n)
  | 0, t => by simp [ctrlSeq]
  | r + 1, t => by
    simp only [ctrlSeq]
    have hv : ∀ v ∈ G.verts, v < G.n := fun v hv => by simpa [Graph.verts] using hv
    have hQ : (G.verts.map (Chan.q t)).Pairwise (RL G.n) := by
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (by intro a b h; exact rl_of_tie rfl h)
    rw [List.pairwise_append]
    refine ⟨hQ, ?_, ?_⟩
    · by_cases hr : r = 0
      · simp [hr]
      · simp only [hr, ite_false]
        rw [List.pairwise_append]
        refine ⟨?_, ctrlSeq_pw G r (t + 1), ?_⟩
        · rw [List.pairwise_map]
          exact List.pairwise_lt_range.imp (by intro a b h; exact rl_of_tie rfl h)
        · intro a ha b hb
          obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ha
          have := ctrlSeq_tk G r (t + 1) b hb
          exact rl_of_tk (by simp only [tk_c, tk_d, tk_q, tk_g]; omega) (hv v hv')
    · intro a ha b hb
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ha
      by_cases hr : r = 0
      · simp [hr] at hb
      · simp only [hr, ite_false, List.mem_append] at hb
        rcases hb with hb | hb
        · obtain ⟨v', _, rfl⟩ := List.mem_map.mp hb
          exact rl_of_tk (by simp [Chan.tk]) (hv v hv')
        · have := ctrlSeq_tk G r (t + 1) b hb
          exact rl_of_tk (by simp only [tk_c, tk_d, tk_q, tk_g]; omega) (hv v hv')

end Mpnn
