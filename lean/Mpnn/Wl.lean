import Mpnn.DeepNet
/-!
# Locality up to renaming and the 1-WL upper bound

* `hid_local_iso`: the corollary of the locality theorem for neighbourhoods that agree
  up to a renaming `σ` of the vertices (in particular, isomorphic neighbourhoods).
* `WLEq`: two vertices have the same colour after `t` rounds of colour refinement
  (1-WL), for the refinement that also records the attribute of the connecting edge.
  `wl_hid`: vertices of the same colour have the same MPNN state. `wl_graph`: graphs
  that 1-WL does not distinguish have the same multiset of final states. This is the
  upper bound of Xu et al. and Morris et al.; the converse for injective functions is
  not mechanised.
* `dnet_yields_simple`: the observable output for the well-formed instances of the paper
  (`Graph.Simple`, Definition `def:wf`).
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-- Two lists of the same length whose elements are related pointwise by `R`. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {l₁ : List α} {l₂ : List β} :
      R a b → Forall₂ R l₁ l₂ → Forall₂ R (a :: l₁) (b :: l₂)

theorem forall₂_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (h : ∀ a b, R a b → f a = g b) {l₁ : List α} {l₂ : List β} (hf : Forall₂ R l₁ l₂) :
    l₁.map f = l₂.map g := by
  induction hf with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.map_cons]
    rw [h _ _ hab, ih]

/-! ### Locality up to renaming -/

/-- `G'` agrees with `G`, along the renaming `σ`, on what an MPNN can see from `v` in
`t` rounds: vertex attributes within distance `t`, and neighbourhoods (as multisets) and
incident edge attributes of the vertices within distance less than `t`. -/
def LocalIso (G G' : Graph XV XE) (σ : Nat → Nat) (t v : Nat) : Prop :=
  (∀ u, Reach G t v u → G.vattr u = G'.vattr (σ u)) ∧
  (∀ s, s < t → ∀ u, Reach G s v u →
    ((G.nbrs u).map σ).Perm (G'.nbrs (σ u)) ∧
    ∀ w, w ∈ G.nbrs u → G.eattr w u = G'.eattr (σ w) (σ u))

/-- Corollary of the locality theorem: if the radius-`t` neighbourhoods of `v` in `G`
and of `σ v` in `G'` correspond under `σ`, the states after `t` rounds are equal. -/
theorem hid_local_iso (G G' : Graph XV XE) (M : Model XV XE H Msg A) (hM : M.PermInv)
    (σ : Nat → Nat) :
    ∀ t v, LocalIso G G' σ t v → hid G M t v = hid G' M t (σ v)
  | 0, v, h => by
    simp only [hid]
    rw [h.1 v rfl]
  | t + 1, v, h => by
    obtain ⟨ha, hn⟩ := h
    have hv : hid G M t v = hid G' M t (σ v) :=
      hid_local_iso G G' M hM σ t v
        ⟨fun u hu => ha u (reach_mono G t v u hu),
         fun s hs u hu => hn s (Nat.lt_succ_of_lt hs) u hu⟩
    obtain ⟨hnb, hea⟩ := hn 0 (Nat.succ_pos t) v rfl
    have hu : ∀ u, u ∈ G.nbrs v → hid G M t u = hid G' M t (σ u) := fun u huv =>
      hid_local_iso G G' M hM σ t u
        ⟨fun x hx => ha x (reach_step G huv hx),
         fun s hs x hx => hn (s + 1) (Nat.succ_lt_succ hs) x (reach_step G huv hx)⟩
    simp only [hid]
    rw [hv]
    congr 1
    rw [← hM (t + 1) _ _ (hnb.map _), List.map_map]
    congr 1
    apply List.map_congr_left
    intro u huv
    simp only [Function.comp]
    rw [hu u huv, hea u huv]

/-! ### Colour refinement -/

/-- `WLEq G G' t v w`: vertex `v` of `G` and vertex `w` of `G'` have the same colour
after `t` rounds of colour refinement. Initially the colour is the vertex attribute. In
each round the new colour consists of the old colour and the multiset of pairs of a
neighbour's old colour and the attribute of the connecting edge; two such multisets are
equal exactly if the neighbourhoods can be matched one to one. -/
def WLEq (G G' : Graph XV XE) : Nat → Nat → Nat → Prop
  | 0,     v, w => G.vattr v = G'.vattr w
  | t + 1, v, w =>
    WLEq G G' t v w ∧
    ∃ l, l.Perm (G'.nbrs w) ∧
      Forall₂ (fun u u' => WLEq G G' t u u' ∧ G.eattr u v = G'.eattr u' w) (G.nbrs v) l

/-- Vertices of the same 1-WL colour have the same MPNN state. -/
theorem wl_hid (G G' : Graph XV XE) (M : Model XV XE H Msg A) (hM : M.PermInv) :
    ∀ t v w, WLEq G G' t v w → hid G M t v = hid G' M t w
  | 0, v, w, h => by
    simp only [hid]
    rw [show G.vattr v = G'.vattr w from h]
  | t + 1, v, w, h => by
    obtain ⟨h0, l, hl, hf⟩ := h
    simp only [hid]
    rw [wl_hid G G' M hM t v w h0]
    congr 1
    rw [← hM (t + 1) _ _ (hl.map _)]
    congr 1
    refine forall₂_map_eq (fun u u' huu => ?_) hf
    rw [wl_hid G G' M hM t u u' huu.1, huu.2]

/-- 1-WL does not distinguish `G` and `G'` after `t` rounds: the multisets of vertex
colours are equal, that is, the vertices can be matched one to one with equal colours. -/
def WLGraphEq (G G' : Graph XV XE) (t : Nat) : Prop :=
  ∃ l, l.Perm G'.verts ∧ Forall₂ (WLEq G G' t) G.verts l

/-- The 1-WL upper bound: if 1-WL does not distinguish `G` and `G'` after `t` rounds,
the multisets of vertex states after `t` rounds are equal. -/
theorem wl_graph (G G' : Graph XV XE) (M : Model XV XE H Msg A) (hM : M.PermInv) (t : Nat)
    (h : WLGraphEq G G' t) :
    (G.verts.map (hid G M t)).Perm (G'.verts.map (hid G' M t)) := by
  obtain ⟨l, hl, hf⟩ := h
  rw [forall₂_map_eq (fun v w hvw => wl_hid G G' M hM t v w hvw) hf]
  exact hl.map _

/-! ### Simple graphs -/

/-- Corollary `cor:obs` for the network term of a well-formed instance of the paper. -/
theorem dnet_yields_simple (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat)
    (hG : G.Simple) (hL : 1 ≤ L) {D : DProc XV XE H Msg A}
    (hs : DTaus (defs G L) M (dnet G L) D) (hst : DStable (defs G L) M D) (ch : Chan)
    (v : Val H Msg) :
    (∃ D', DTrans (defs G L) M D (.out ch v) D') ↔
      ∃ w, w < G.n ∧ ch = Chan.o w ∧ v = .st (hid G M L w) :=
  dnet_yields G M L hG.toWfNonempty hL hs hst ch v

end Mpnn
