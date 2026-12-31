import Mpnn.Chans
/-!
# Every send has a receiver (converse of the channel-use invariant)

For a symmetric graph (neighbour relation symmetric, neighbours in range), every
channel of the network other than a final-output channel `o v` occurs in an output
prefix iff it occurs in an input prefix. Together with `network_outs_nodup` /
`network_ins_nodup` this says: each internal channel has exactly one sender and
exactly one receiver, i.e. every send is matched by a receive.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-- Symmetric simple graph with neighbours in range. -/
structure Graph.Wf (G : Graph XV XE) : Prop where
  nodup : ∀ v, (G.nbrs v).Nodup
  symm  : ∀ u v, v ∈ G.nbrs u → u ∈ G.nbrs v
  bound : ∀ u v, v ∈ G.nbrs u → u < G.n ∧ v < G.n

theorem Graph.Wf.simple {G : Graph XV XE} (h : G.Wf) : G.Simple := ⟨h.nodup⟩

theorem mem_edges (G : Graph XV XE) (u v : Nat) : (u, v) ∈ G.edges ↔ u < G.n ∧ v ∈ G.nbrs u := by
  simp [Graph.edges, Graph.verts]

/-! ### Exact membership in the closed forms -/

theorem mem_vertOuts (G : Graph XV XE) (v : Nat) : ∀ k t ch, ch ∈ vertOuts G k t v ↔
    (∃ s u, t ≤ s ∧ s < t + k ∧ u ∈ G.nbrs v ∧ ch = Chan.c s v u) ∨
    (∃ s, t ≤ s ∧ s < t + k ∧ ch = Chan.q s v) ∨ (ch = Chan.o v ∧ 0 < k)
  | 0, t, ch => by
    constructor
    · intro h; simp [vertOuts] at h
    · rintro (⟨s, u, h1, h2, _⟩ | ⟨s, h1, h2, _⟩ | ⟨_, h⟩) <;> omega
  | k + 1, t, ch => by
    simp only [vertOuts, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · intro h
      rcases h with ⟨u, hu, rfl⟩ | rfl | h
      · exact Or.inl ⟨t, u, Nat.le_refl _, by omega, hu, rfl⟩
      · exact Or.inr (Or.inl ⟨t, Nat.le_refl _, by omega, rfl⟩)
      · by_cases hk : k = 0
        · simp [hk] at h; exact Or.inr (Or.inr ⟨h, by omega⟩)
        · simp only [hk, ite_false] at h
          rcases (mem_vertOuts G v k (t + 1) ch).mp h with
            ⟨s, u, h1, h2, h3, e⟩ | ⟨s, h1, h2, e⟩ | ⟨e, h2⟩
          · exact Or.inl ⟨s, u, by omega, by omega, h3, e⟩
          · exact Or.inr (Or.inl ⟨s, by omega, by omega, e⟩)
          · exact Or.inr (Or.inr ⟨e, by omega⟩)
    · rintro (⟨s, u, h1, h2, hu, rfl⟩ | ⟨s, h1, h2, rfl⟩ | ⟨rfl, _⟩)
      · by_cases hs : s = t
        · subst hs; exact Or.inl ⟨u, hu, rfl⟩
        · have hk : k ≠ 0 := by omega
          refine Or.inr (Or.inr ?_)
          simp only [hk, ite_false]
          exact (mem_vertOuts G v k (t + 1) _).mpr (Or.inl ⟨s, u, by omega, by omega, hu, rfl⟩)
      · by_cases hs : s = t
        · subst hs; exact Or.inr (Or.inl rfl)
        · have hk : k ≠ 0 := by omega
          refine Or.inr (Or.inr ?_)
          simp only [hk, ite_false]
          exact (mem_vertOuts G v k (t + 1) _).mpr (Or.inr (Or.inl ⟨s, by omega, by omega, rfl⟩))
      · by_cases hk : k = 0
        · simp [hk]
        · refine Or.inr (Or.inr ?_)
          simp only [hk, ite_false]
          exact (mem_vertOuts G v k (t + 1) _).mpr (Or.inr (Or.inr ⟨rfl, by omega⟩))

theorem mem_vertIns (G : Graph XV XE) (v : Nat) : ∀ k t ch, ch ∈ vertIns G k t v ↔
    (∃ s u, t ≤ s ∧ s < t + k ∧ u ∈ G.nbrs v ∧ ch = Chan.d s u v) ∨
    (∃ s, t ≤ s ∧ s + 1 < t + k ∧ ch = Chan.g s v)
  | 0, t, ch => by
    constructor
    · intro h; simp [vertIns] at h
    · rintro (⟨s, u, h1, h2, _⟩ | ⟨s, h1, h2, _⟩) <;> omega
  | k + 1, t, ch => by
    simp only [vertIns, List.mem_append, List.mem_map]
    constructor
    · intro h
      rcases h with ⟨u, hu, rfl⟩ | h
      · exact Or.inl ⟨t, u, Nat.le_refl _, by omega, hu, rfl⟩
      · by_cases hk : k = 0
        · simp [hk] at h
        · simp only [hk, ite_false, List.mem_cons] at h
          rcases h with rfl | h
          · exact Or.inr ⟨t, Nat.le_refl _, by omega, rfl⟩
          · rcases (mem_vertIns G v k (t + 1) ch).mp h with ⟨s, u, h1, h2, h3, e⟩ | ⟨s, h1, h2, e⟩
            · exact Or.inl ⟨s, u, by omega, by omega, h3, e⟩
            · exact Or.inr ⟨s, by omega, by omega, e⟩
    · rintro (⟨s, u, h1, h2, hu, rfl⟩ | ⟨s, h1, h2, rfl⟩)
      · by_cases hs : s = t
        · subst hs; exact Or.inl ⟨u, hu, rfl⟩
        · have hk : k ≠ 0 := by omega
          refine Or.inr ?_
          simp only [hk, ite_false, List.mem_cons]
          exact Or.inr ((mem_vertIns G v k (t + 1) _).mpr (Or.inl ⟨s, u, by omega, by omega, hu, rfl⟩))
      · have hk : k ≠ 0 := by omega
        refine Or.inr ?_
        simp only [hk, ite_false, List.mem_cons]
        by_cases hs : s = t
        · subst hs; exact Or.inl rfl
        · exact Or.inr ((mem_vertIns G v k (t + 1) _).mpr (Or.inr ⟨s, by omega, by omega, rfl⟩))

theorem mem_ctrlOuts (G : Graph XV XE) : ∀ r t ch, ch ∈ ctrlOuts G r t ↔
    ∃ s v, t ≤ s ∧ s + 1 < t + r ∧ v < G.n ∧ ch = Chan.g s v
  | 0, t, ch => by
    constructor
    · intro h; simp [ctrlOuts] at h
    · rintro ⟨s, v, h1, h2, _⟩; omega
  | r + 1, t, ch => by
    by_cases hr : r = 0
    · subst hr
      constructor
      · intro h; simp [ctrlOuts] at h
      · rintro ⟨s, v, h1, h2, _⟩; omega
    · simp only [ctrlOuts, hr, ite_false, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨v, hv, rfl⟩ | h)
        · exact ⟨t, v, Nat.le_refl _, by omega, by simpa [Graph.verts] using hv, rfl⟩
        · obtain ⟨s, v, h1, h2, h3, e⟩ := (mem_ctrlOuts G r (t + 1) ch).mp h
          exact ⟨s, v, by omega, by omega, h3, e⟩
      · rintro ⟨s, v, h1, h2, h3, rfl⟩
        by_cases hs : s = t
        · subst hs; exact Or.inl ⟨v, by simpa [Graph.verts] using h3, rfl⟩
        · exact Or.inr ((mem_ctrlOuts G r (t + 1) _).mpr ⟨s, v, by omega, by omega, h3, rfl⟩)

theorem mem_ctrlIns (G : Graph XV XE) : ∀ r t ch, ch ∈ ctrlIns G r t ↔
    ∃ s v, t ≤ s ∧ s < t + r ∧ v < G.n ∧ ch = Chan.q s v
  | 0, t, ch => by
    constructor
    · intro h; simp [ctrlIns] at h
    · rintro ⟨s, v, h1, h2, _⟩; omega
  | r + 1, t, ch => by
    simp only [ctrlIns, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨v, hv, rfl⟩ | h)
      · exact ⟨t, v, Nat.le_refl _, by omega, by simpa [Graph.verts] using hv, rfl⟩
      · by_cases hr : r = 0
        · simp [hr] at h
        · simp only [hr, ite_false] at h
          obtain ⟨s, v, h1, h2, h3, e⟩ := (mem_ctrlIns G r (t + 1) ch).mp h
          exact ⟨s, v, by omega, by omega, h3, e⟩
    · rintro ⟨s, v, h1, h2, h3, rfl⟩
      by_cases hs : s = t
      · subst hs; exact Or.inl ⟨v, by simpa [Graph.verts] using h3, rfl⟩
      · have hr : r ≠ 0 := by omega
        refine Or.inr ?_
        simp only [hr, ite_false]
        exact (mem_ctrlIns G r (t + 1) _).mpr ⟨s, v, by omega, by omega, h3, rfl⟩

/-! ### Membership in the whole network, per channel kind -/

theorem mem_netOuts_c (G : Graph XV XE) (L t u v : Nat) :
    Chan.c t u v ∈ netOuts G L ↔ 1 ≤ t ∧ t ≤ L ∧ u < G.n ∧ v ∈ G.nbrs u := by
  simp [netOuts, mem_vertOuts, mem_ctrlOuts, Graph.verts, mem_edges]
  grind

theorem mem_netIns_c (G : Graph XV XE) (L t u v : Nat) :
    Chan.c t u v ∈ netIns G L ↔ 1 ≤ t ∧ t ≤ L ∧ u < G.n ∧ v ∈ G.nbrs u := by
  simp [netIns, mem_vertIns, mem_ctrlIns, Graph.verts, mem_edges]
  constructor
  · rintro ⟨a, ha, a1, b, ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨by omega, by omega, h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨t - 1, by omega, u, v, ⟨h3, h4⟩, by omega, rfl, rfl⟩

theorem mem_netOuts_d (G : Graph XV XE) (L t u v : Nat) :
    Chan.d t u v ∈ netOuts G L ↔ 1 ≤ t ∧ t ≤ L ∧ u < G.n ∧ v ∈ G.nbrs u := by
  simp [netOuts, mem_vertOuts, mem_ctrlOuts, Graph.verts, mem_edges]
  constructor
  · rintro ⟨a, ha, a1, b, ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨by omega, by omega, h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨t - 1, by omega, u, v, ⟨h3, h4⟩, by omega, rfl, rfl⟩

theorem mem_netIns_d (G : Graph XV XE) (L t u v : Nat) :
    Chan.d t u v ∈ netIns G L ↔ 1 ≤ t ∧ t ≤ L ∧ v < G.n ∧ u ∈ G.nbrs v := by
  simp [netIns, mem_vertIns, mem_ctrlIns, Graph.verts, mem_edges]
  grind

theorem mem_netOuts_q (G : Graph XV XE) (L t v : Nat) :
    Chan.q t v ∈ netOuts G L ↔ 1 ≤ t ∧ t ≤ L ∧ v < G.n := by
  simp [netOuts, mem_vertOuts, mem_ctrlOuts, Graph.verts, mem_edges]
  grind

theorem mem_netIns_q (G : Graph XV XE) (L t v : Nat) :
    Chan.q t v ∈ netIns G L ↔ 1 ≤ t ∧ t ≤ L ∧ v < G.n := by
  simp [netIns, mem_vertIns, mem_ctrlIns, Graph.verts, mem_edges]
  grind

theorem mem_netOuts_g (G : Graph XV XE) (L t v : Nat) :
    Chan.g t v ∈ netOuts G L ↔ 1 ≤ t ∧ t < L ∧ v < G.n := by
  simp [netOuts, mem_vertOuts, mem_ctrlOuts, Graph.verts, mem_edges]
  grind

theorem mem_netIns_g (G : Graph XV XE) (L t v : Nat) :
    Chan.g t v ∈ netIns G L ↔ 1 ≤ t ∧ t < L ∧ v < G.n := by
  simp [netIns, mem_vertIns, mem_ctrlIns, Graph.verts, mem_edges]
  grind

theorem mem_netOuts_o (G : Graph XV XE) (L v : Nat) :
    Chan.o v ∈ netOuts G L ↔ 1 ≤ L ∧ v < G.n := by
  simp [netOuts, mem_vertOuts, mem_ctrlOuts, Graph.verts, mem_edges]
  grind

theorem not_mem_netIns_o (G : Graph XV XE) (L v : Nat) : Chan.o v ∉ netIns G L := by
  simp [netIns, mem_vertIns, mem_ctrlIns, Graph.verts]

theorem count_one_of_nodup {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, l.Nodup → a ∈ l → l.count a = 1
  | [], _, h => by simp at h
  | x :: xs, hn, h => by
    rw [List.nodup_cons] at hn
    by_cases hx : x = a
    · subst hx; simp [List.count_cons, List.count_eq_zero_of_not_mem hn.1]
    · have : a ∈ xs := by simpa [Ne.symm hx] using h
      simp [List.count_cons, hx, count_one_of_nodup a xs hn.2 this]

/-- Every internal channel that is sent on is also received on, and conversely. -/
theorem network_matched (G : Graph XV XE) (hG : G.Wf) (L : Nat) (ch : Chan)
    (hch : ∀ v, ch ≠ Chan.o v) : ch ∈ netOuts G L ↔ ch ∈ netIns G L := by
  cases ch with
  | c t u v => rw [mem_netOuts_c, mem_netIns_c]
  | d t u v =>
    rw [mem_netOuts_d, mem_netIns_d]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, (hG.bound u v h4).2, hG.symm u v h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, (hG.bound v u h4).2, hG.symm v u h4⟩
  | q t v => rw [mem_netOuts_q, mem_netIns_q]
  | g t v => rw [mem_netOuts_g, mem_netIns_g]
  | o v => exact absurd rfl (hch v)

/-- Final outputs are sent (for `L ≥ 1`, every vertex) but never received internally. -/
theorem network_final_outputs (G : Graph XV XE) (L v : Nat) :
    (Chan.o v ∈ netOuts G L ↔ 1 ≤ L ∧ v < G.n) ∧ Chan.o v ∉ netIns G L :=
  ⟨mem_netOuts_o G L v, not_mem_netIns_o G L v⟩

/-- Message completeness, static form: every internal channel has exactly one sender
and exactly one receiver prefix, or none at all; no prefix is left unmatched. -/
theorem network_exactly_once (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.Wf) (ch : Chan)
    (hch : ∀ v, ch ≠ Chan.o v) :
    (((network G M L).flatMap Proc.outs).count ch = 1 ∧
     ((network G M L).flatMap Proc.ins).count ch = 1) ∨
    (((network G M L).flatMap Proc.outs).count ch = 0 ∧
     ((network G M L).flatMap Proc.ins).count ch = 0) := by
  have h1 := network_outs_nodup G M L hG.simple
  have h2 := network_ins_nodup G M L hG.simple
  rw [network_outs] at h1 ⊢
  rw [network_ins] at h2 ⊢
  have hm := network_matched G hG L ch hch
  by_cases hmem : ch ∈ netOuts G L
  · left
    exact ⟨count_one_of_nodup _ _ h1 hmem, count_one_of_nodup _ _ h2 (hm.mp hmem)⟩
  · right
    exact ⟨List.count_eq_zero_of_not_mem hmem, List.count_eq_zero_of_not_mem (fun h => hmem (hm.mpr h))⟩

end Mpnn
