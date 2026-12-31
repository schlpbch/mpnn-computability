import Mpnn.Invariant
/-!
# Ranks: program order is consistent with a global event order

Every internal channel gets a rank `tk * N + tie` (round/kind, then a tie-break: the
position in the relevant neighbour list for message channels, the vertex for control
channels). `Proc.seq` lists the internal channels of a term in program order. For the
generated network, `seq` is strictly increasing in rank (needs duplicate-free neighbour
lists and `N = |V|`; the lists may be in any order). This is the static ingredient of the progress (deadlock-freedom) argument.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-- Simple graph with a non-empty vertex set. Neighbour lists may be in any order. -/
structure Graph.Wfp (G : Graph XV XE) : Prop extends G.Wf where
  pos    : 0 < G.n

/-- Position of `u` in the list `l` (`l.length` if absent). -/
def lpos : List Nat → Nat → Nat
  | [],      _ => 0
  | x :: xs, u => if u = x then 0 else lpos xs u + 1

theorem lpos_lt : ∀ {l : List Nat} {u : Nat}, u ∈ l → lpos l u < l.length
  | x :: xs, u, h => by
    simp only [lpos, List.length_cons]
    by_cases hu : u = x
    · simp [hu]
    · simp only [hu, ite_false]
      have := lpos_lt (l := xs) (u := u) (by simpa [hu] using h)
      omega

theorem pw_mem_imp {α : Type} {R S : α → α → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.Pairwise R → l.Pairwise S
  | [], _, _ => List.Pairwise.nil
  | x :: xs, h, hp => by
    rw [List.pairwise_cons] at hp ⊢
    exact ⟨fun b hb => h x (by simp) b (by simp [hb]) (hp.1 b hb),
      pw_mem_imp xs (fun a ha b hb => h a (by simp [ha]) b (by simp [hb])) hp.2⟩

/-- In a duplicate-free list, positions strictly increase along the list. -/
theorem lpos_pairwise : ∀ l : List Nat, l.Nodup → l.Pairwise (fun a b => lpos l a < lpos l b)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro b hb
      have : b ≠ x := fun e => h.1 (e ▸ hb)
      simp [lpos, this]
    · refine pw_mem_imp xs ?_ (lpos_pairwise xs h.2)
      intro a ha b hb hab
      have h1 : a ≠ x := fun e => h.1 (e ▸ ha)
      have h2 : b ≠ x := fun e => h.1 (e ▸ hb)
      simp only [lpos, h1, h2, ite_false]
      omega

/-- Pigeonhole: a duplicate-free list of numbers below `n` has length at most `n`. -/
theorem nodup_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, l, _, h => by
    cases l with
    | nil => simp
    | cons x xs => exact absurd (h x (by simp)) (by omega)
  | n + 1, l, hn, h => by
    by_cases hm : n ∈ l
    · have h1 := nodup_length_le n (l.erase n) (hn.erase n) (by
        intro x hx
        have := (hn.mem_erase_iff).1 hx
        have := h x this.2
        omega)
      rw [List.length_erase_of_mem hm] at h1
      omega
    · have h1 := nodup_length_le n l hn (by
        intro x hx
        have := h x hx
        have : x ≠ n := fun e => hm (e ▸ hx)
        omega)
      omega

theorem nbrs_length_le {G : Graph XV XE} (hG : G.Wf) (v : Nat) : (G.nbrs v).length ≤ G.n :=
  nodup_length_le _ _ (hG.nodup v) (fun u hu => (hG.bound v u hu).2)

/-- The position of a neighbour in a neighbour list is below `|V|`. -/
theorem tie_lt {G : Graph XV XE} (hG : G.Wf) {v u : Nat} (hu : u ∈ G.nbrs v) :
    lpos (G.nbrs v) u < G.n :=
  Nat.lt_of_lt_of_le (lpos_lt hu) (nbrs_length_le hG v)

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

/-- Tie-break within a round and kind: for message channels, the position of the sender or
of the source in the relevant neighbour list; for control channels, the vertex. -/
def Chan.tie (G : Graph XV XE) : Chan → Nat
  | .c _ a b => lpos (G.nbrs a) b
  | .d _ a b => lpos (G.nbrs b) a
  | .q _ v   => v
  | .g _ v   => v
  | .o _     => 0

def Chan.rk (G : Graph XV XE) (N : Nat) (ch : Chan) : Nat := ch.tk * N + ch.tie G

def RL (G : Graph XV XE) (N : Nat) (a b : Chan) : Prop := a.rk G N < b.rk G N

theorem rl_of_tk {G : Graph XV XE} {N : Nat} {a b : Chan} (h : a.tk < b.tk) (ht : a.tie G < N) : RL G N a b := by
  unfold RL Chan.rk
  have : (a.tk + 1) * N ≤ b.tk * N := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem rl_of_tie {G : Graph XV XE} {N : Nat} {a b : Chan} (h : a.tk = b.tk) (ht : a.tie G < b.tie G) : RL G N a b := by
  unfold RL Chan.rk; rw [h]; omega

/-! ### `seq`: internal channels in program order -/

def Proc.seq : (Proc H Msg) → List Chan
  | .nil        => []
  | .out ch _ k => if ch.internal then ch :: k.seq else k.seq
  | .inp ch k   => ch :: (k .unit).seq
  | .par p q    => p.seq ++ q.seq

def Proc.isPar : (Proc H Msg) → Bool
  | .par _ _ => true
  | _        => false

def vertSeq (G : Graph XV XE) : Nat → Nat → Nat → List Chan
  | 0,     _, _ => []
  | k + 1, t, v =>
    (G.nbrs v).map (Chan.c t v) ++
      ((G.nbrs v).map (fun u => Chan.d t u v) ++
        Chan.q t v :: (if k = 0 then [] else Chan.g t v :: vertSeq G k (t + 1) v))

def ctrlSeq (G : Graph XV XE) : Nat → Nat → List Chan
  | 0,     _ => []
  | r + 1, t =>
    G.verts.map (Chan.q t) ++ (if r = 0 then [] else G.verts.map (Chan.g t) ++ ctrlSeq G r (t + 1))

theorem sendAll_seq (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) :
    ∀ (ns : List Nat) (K : (Proc H Msg)), (sendAll G M t v h ns K).seq = ns.map (Chan.c t v) ++ K.seq
  | [], K => by simp [sendAll]
  | u :: us, K => by simp [sendAll, Proc.seq, Chan.internal, sendAll_seq G M t v h us K]

theorem recvAll_seq (t v : Nat) (Z : List Chan) :
    ∀ (ns : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)), (∀ a, (K a).seq = Z) →
      (recvAll t v ns acc K).seq = ns.map (fun u => Chan.d t u v) ++ Z
  | [], acc, K, h => by simp [recvAll, h]
  | u :: us, acc, K, h => by simp [recvAll, Proc.seq, recvAll_seq t v Z us _ K h]

theorem vert_seq (G : Graph XV XE) (M : Model XV XE H Msg A) : ∀ k t v h, (vert G M k t v h).seq = vertSeq G k t v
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
    ∀ (vs : List Nat) (K : (Proc H Msg)), (ackAll t vs K).seq = vs.map (Chan.q t) ++ K.seq
  | [], K => by simp [ackAll]
  | v :: vs, K => by simp [ackAll, Proc.seq, ackAll_seq t vs K]

theorem parAll_seq : ∀ l : List (Proc H Msg), (parAll l).seq = l.flatMap Proc.seq
  | [] => by simp [parAll, Proc.seq]
  | p :: ps => by simp [parAll, Proc.seq, parAll_seq ps]

theorem ctrl_seq (G : Graph XV XE) : ∀ r t, (ctrl (H := H) (Msg := Msg) G r t).seq = ctrlSeq G r t
  | 0, t => by simp [ctrl, ctrlSeq, Proc.seq]
  | r + 1, t => by
    simp only [ctrl]
    rw [ackAll_seq]
    by_cases hr : r = 0
    · simp [hr, ctrlSeq, Proc.seq]
    · simp [hr, ctrlSeq, parAll_seq, Proc.seq, Chan.internal, List.flatMap_map, Function.comp_def,
        flatMap_singleton', ctrl_seq G r (t + 1)]

/-! ### Rank facts for the closed forms -/

theorem vertSeq_tk (G : Graph XV XE) (v : Nat) : ∀ k t b, b ∈ vertSeq G k t v → 4 * t ≤ b.tk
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

theorem ctrlSeq_tk (G : Graph XV XE) : ∀ r t b, b ∈ ctrlSeq G r t → 4 * t + 2 ≤ b.tk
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

theorem qrest_tk (G : Graph XV XE) (v k t : Nat) :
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

theorem vertSeq_pw (G : Graph XV XE) (v N : Nat) (hv : v < N) (hs : (G.nbrs v).Nodup)
    (hb : (G.nbrs v).length ≤ N) : ∀ k t, (vertSeq G k t v).Pairwise (RL G N)
  | 0, t => by simp [vertSeq]
  | k + 1, t => by
    have ih := vertSeq_pw G v N hv hs hb k (t + 1)
    simp only [vertSeq]
    have hA : ((G.nbrs v).map (Chan.c t v)).Pairwise (RL G N) := by
      rw [List.pairwise_map]
      exact (lpos_pairwise _ hs).imp (by intro a b h; exact rl_of_tie rfl h)
    have hB : ((G.nbrs v).map (fun u => Chan.d t u v)).Pairwise (RL G N) := by
      rw [List.pairwise_map]
      exact (lpos_pairwise _ hs).imp (by intro a b h; exact rl_of_tie rfl h)
    have hQ : (Chan.q t v :: (if k = 0 then [] else Chan.g t v :: vertSeq G k (t + 1) v)).Pairwise (RL G N) := by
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
      exact rl_of_tk (by simp only [tk_c, tk_d, tk_q, tk_g]; omega) (Nat.lt_of_lt_of_le (lpos_lt hu) hb)
    · intro a ha b hb'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      have hu' := Nat.lt_of_lt_of_le (lpos_lt hu) hb
      rcases List.mem_append.mp hb' with hb' | hb'
      · obtain ⟨u', _, rfl⟩ := List.mem_map.mp hb'
        exact rl_of_tk (by simp [Chan.tk]) hu'
      · have := qrest_tk G v k t b hb'
        exact rl_of_tk (by simp only [tk_c, tk_d, tk_q, tk_g]; omega) hu'

theorem ctrlSeq_pw (G : Graph XV XE) : ∀ r t, (ctrlSeq G r t).Pairwise (RL G G.n)
  | 0, t => by simp [ctrlSeq]
  | r + 1, t => by
    simp only [ctrlSeq]
    have hv : ∀ v ∈ G.verts, v < G.n := fun v hv => by simpa [Graph.verts] using hv
    have hQ : (G.verts.map (Chan.q t)).Pairwise (RL G G.n) := by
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
