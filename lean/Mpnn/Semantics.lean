/-!
# MPNN semantics (paper §2–3)

Vertices are `Nat`s `0 .. n-1`. Vertex attributes, edge attributes, hidden states,
messages and aggregates are arbitrary types, and the local functions are arbitrary
functions. Neighbourhoods are lists and aggregation is applied to the list of messages in
neighbour order; `Model.PermInv` states that aggregation depends only on the multiset,
and `hid_perm` that the states are then independent of the enumeration.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

structure Graph (XV XE : Type) where
  n     : Nat
  nbrs  : Nat → List Nat        -- N_G(v)
  vattr : Nat → XV              -- λ_V
  eattr : Nat → Nat → XE        -- λ_E({u,v}); symmetric

def Graph.verts (G : Graph XV XE) : List Nat := List.range G.n

/-- Sender-state MPNN over arbitrary data types: vertex attributes `XV`, edge
attributes `XE`, hidden states `H`, messages `Msg`, aggregates `A`.
`μ t h e`, `agg t msgs`, `φ t h a`. -/
structure Model (XV XE H Msg A : Type) where
  ι   : XV → H
  μ   : Nat → H → XE → Msg
  agg : Nat → List Msg → A
  φ   : Nat → H → A → H

/-- `hid G M t v` is `h_v^{(t)}`. -/
def hid (G : Graph XV XE) (M : Model XV XE H Msg A) : Nat → Nat → H
  | 0,     v => M.ι (G.vattr v)
  | t + 1, v =>
    M.φ (t + 1) (hid G M t v)
      (M.agg (t + 1) ((G.nbrs v).map fun u => M.μ (t + 1) (hid G M t u) (G.eattr u v)))

/-! ### Well-formedness

Four conditions on a graph presentation, each extending the previous one. The channel
lemmas need only `NodupNbrs`; the protocol theorems are proved under `WfNonempty`;
`Simple` is the well-formed instance of the paper (Definition `def:wf`). -/

/-- Neighbour lists without repetitions. -/
structure Graph.NodupNbrs (G : Graph XV XE) : Prop where
  nodup : ∀ v, (G.nbrs v).Nodup

/-- Repetition-free, symmetric neighbourhoods with all vertices in range. Self-neighbours
and direction-dependent edge attributes are allowed; the vertex set may be empty. -/
structure Graph.Wf (G : Graph XV XE) : Prop where
  nodup : ∀ v, (G.nbrs v).Nodup
  symm  : ∀ u v, v ∈ G.nbrs u → u ∈ G.nbrs v
  bound : ∀ u v, v ∈ G.nbrs u → u < G.n ∧ v < G.n

theorem Graph.Wf.nodupNbrs {G : Graph XV XE} (h : G.Wf) : G.NodupNbrs := ⟨h.nodup⟩

/-- `Wf` with at least one vertex: the hypothesis of the protocol theorems. -/
structure Graph.WfNonempty (G : Graph XV XE) : Prop extends G.Wf where
  pos    : 0 < G.n

/-- A finite simple attributed graph, as in the paper: in addition, no vertex is its own
neighbour and edge attributes do not depend on the direction. -/
structure Graph.Simple (G : Graph XV XE) : Prop extends G.WfNonempty where
  irrefl : ∀ v, v ∉ G.nbrs v
  esymm  : ∀ u v, G.eattr u v = G.eattr v u

/-- Aggregation depends only on the multiset of messages. -/
def Model.PermInv (M : Model XV XE H Msg A) : Prop :=
  ∀ t (l l' : List Msg), l.Perm l' → M.agg t l = M.agg t l'

/-- With multiset aggregation, the MPNN states do not depend on the enumeration of the
neighbourhoods: two presentations of the same attributed graph give the same states. -/
theorem hid_perm (G G' : Graph XV XE) (M : Model XV XE H Msg A) (hM : M.PermInv)
    (hn : ∀ v, (G.nbrs v).Perm (G'.nbrs v)) (hv : G.vattr = G'.vattr)
    (he : G.eattr = G'.eattr) : ∀ t v, hid G M t v = hid G' M t v
  | 0, v => by simp [hid, hv]
  | t + 1, v => by
    have ih := hid_perm G G' M hM hn hv he t
    simp only [hid, ih, he]
    congr 1
    exact hM _ _ _ ((hn v).map _)

end Mpnn
