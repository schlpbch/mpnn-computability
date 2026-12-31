/-!
# MPNN semantics (paper §2–3)

Vertices are `Nat`s `0 .. n-1`. Hidden states, messages and aggregates are all `Nat`
for now (the worked example of Appendix B); the structure is kept generic in the
local functions. Neighbourhoods are lists; the aggregation functions are expected to be
permutation-invariant (the multiset requirement of the paper), which is a hypothesis
to be added when proving theorems.
-/
namespace Mpnn

structure Graph where
  n     : Nat
  nbrs  : Nat → List Nat        -- N_G(v)
  vattr : Nat → Nat             -- λ_V
  eattr : Nat → Nat → Nat       -- λ_E({u,v}); symmetric

def Graph.verts (G : Graph) : List Nat := List.range G.n

/-- Sender-state MPNN: `μ t h e`, `agg t msgs`, `φ t h a`. -/
structure Model where
  ι   : Nat → Nat
  μ   : Nat → Nat → Nat → Nat
  agg : Nat → List Nat → Nat
  φ   : Nat → Nat → Nat → Nat

/-- `hid G M t v` is `h_v^{(t)}`. -/
def hid (G : Graph) (M : Model) : Nat → Nat → Nat
  | 0,     v => M.ι (G.vattr v)
  | t + 1, v =>
    M.φ (t + 1) (hid G M t v)
      (M.agg (t + 1) ((G.nbrs v).map fun u => M.μ (t + 1) (hid G M t u) (G.eattr u v)))

end Mpnn
