import Mpnn.Step
/-! # Worked example: path a–b–c, L = 2 (paper Appendix B) -/
namespace Mpnn

def g3 : Graph Nat Nat where
  n     := 3
  nbrs  := fun v => if v = 0 then [1] else if v = 1 then [0, 2] else [1]
  vattr := fun v => v + 1
  eattr := fun _ _ => 0

def m3 : Model Nat Nat Nat Nat Nat where
  ι   := id
  μ   := fun _ h e => h + e
  agg := fun _ l => l.sum
  φ   := fun _ h s => h + s

/-- Reference MPNN states after 1 and 2 rounds. -/
example : g3.verts.map (hid g3 m3 1) = [3, 6, 5]  := by decide
example : g3.verts.map (hid g3 m3 2) = [9, 14, 11] := by decide

def result : Nat × List (Proc Nat Nat) := runCount 1000 0 (network g3 m3 2)

/-- 25 internal rendezvous = 4mL + 2nL − n. -/
example : result.1 = 25 := by decide
/-- No deadlock: only the three final outputs remain. -/
example : finished result.2 = true := by decide
/-- The network's observable output is exactly `H_2`. -/
example : [0, 1, 2].map (fun v => ((outputs result.2).find? (·.1 = v)).map (·.2))
            = [some 9, some 14, some 11] := by decide

/-- A genuine `Step`-trace (every step is a legal τ-step under *any* schedule semantics)
from the initial network to a terminal configuration. -/
theorem trace : Steps (network g3 m3 2) result.2 := runCount_sound 1000 0 _
theorem terminal : Terminal result.2 := finished_terminal (by decide)

#eval (result.1, outputs result.2)

end Mpnn
