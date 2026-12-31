import Mpnn.Semantics
/-!
# Radius-`L` locality (paper, Section "Locality")

`Reach G t v u`: `u` is within distance `t` of `v`, following neighbour lists from `v`.
`LocalEq G G' t v`: `G` and `G'` agree on what an MPNN can see from `v` in `t` rounds,
namely the vertex attributes within distance `t`, and the neighbour lists and incident
edge attributes of the vertices within distance less than `t`. This is implied by
equality of the attributed induced subgraphs on the radius-`t` ball.

`hid_local`: the state `h_v^{(t)}` is the same in `G` and `G'`.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-- `u` is within distance `t` of `v`. -/
def Reach (G : Graph XV XE) : Nat → Nat → Nat → Prop
  | 0,     v, u => u = v
  | t + 1, v, u => u = v ∨ ∃ w, w ∈ G.nbrs v ∧ Reach G t w u

theorem reach_self (G : Graph XV XE) : ∀ t v, Reach G t v v
  | 0, _ => rfl
  | _ + 1, _ => Or.inl rfl

theorem reach_mono (G : Graph XV XE) : ∀ t v u, Reach G t v u → Reach G (t + 1) v u
  | 0, v, u, h => Or.inl h
  | t + 1, v, u, h => by
    rcases h with h | ⟨w, hw, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, reach_mono G t w u h⟩

theorem reach_step (G : Graph XV XE) {t v w u : Nat} (hw : w ∈ G.nbrs v)
    (h : Reach G t w u) : Reach G (t + 1) v u := Or.inr ⟨w, hw, h⟩

/-- `G` and `G'` agree on the part of the graph visible from `v` in `t` rounds. -/
def LocalEq (G G' : Graph XV XE) (t v : Nat) : Prop :=
  (∀ u, Reach G t v u → G.vattr u = G'.vattr u) ∧
  (∀ s, s < t → ∀ u, Reach G s v u →
    G.nbrs u = G'.nbrs u ∧ ∀ w, w ∈ G.nbrs u → G.eattr w u = G'.eattr w u)

/-- Radius-`t` locality: the state of `v` after `t` rounds depends only on the
attributed radius-`t` neighbourhood of `v`. -/
theorem hid_local (G G' : Graph XV XE) (M : Model XV XE H Msg A) :
    ∀ t v, LocalEq G G' t v → hid G M t v = hid G' M t v
  | 0, v, h => by
    simp only [hid]
    rw [h.1 v rfl]
  | t + 1, v, h => by
    obtain ⟨ha, hn⟩ := h
    have hv : hid G M t v = hid G' M t v :=
      hid_local G G' M t v
        ⟨fun u hu => ha u (reach_mono G t v u hu),
         fun s hs u hu => hn s (Nat.lt_succ_of_lt hs) u hu⟩
    obtain ⟨hnb, hea⟩ := hn 0 (Nat.succ_pos t) v rfl
    have hu : ∀ u, u ∈ G.nbrs v → hid G M t u = hid G' M t u := fun u huv =>
      hid_local G G' M t u
        ⟨fun x hx => ha x (reach_step G huv hx),
         fun s hs x hx => hn (s + 1) (Nat.succ_lt_succ hs) x (reach_step G huv hx)⟩
    simp only [hid]
    rw [hv, ← hnb]
    congr 2
    apply List.map_congr_left
    intro u huv
    rw [hu u huv, hea u huv]

end Mpnn
