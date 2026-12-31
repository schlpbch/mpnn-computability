import Mpnn.Semantics
/-!
# VP-CCS fragment and translation (paper §4)

Input prefixes use higher-order abstract syntax (`Nat → Proc`), which avoids
variable binding/capture. `let` is evaluated in the meta-language, since it is a
deterministic local computation. A configuration is the parallel composition of
its components as a list ("soup"); restriction is implicit: every channel except
`o v` is internal.
-/
namespace Mpnn

inductive Chan
  | c (t u v : Nat)   -- sender u → relay of (u,v), round t
  | d (t u v : Nat)   -- relay of (u,v) → receiver v
  | q (t v : Nat)     -- acknowledgement of v for round t
  | g (t v : Nat)     -- release of v after round t
  | o (v : Nat)       -- free output channel for the final state
  deriving DecidableEq

inductive Proc
  | nil
  | out (ch : Chan) (val : Nat) (k : Proc)
  | inp (ch : Chan) (k : Nat → Proc)
  | par (p q : Proc)

instance : Inhabited Proc := ⟨.nil⟩

def parAll : List Proc → Proc
  | []      => .nil
  | p :: ps => .par p (parAll ps)

/-! ### Translation -/

def sendAll (G : Graph) (M : Model) (t v h : Nat) : List Nat → Proc → Proc
  | [],      k => k
  | u :: us, k => .out (.c t v u) (M.μ t h (G.eattr v u)) (sendAll G M t v h us k)

def recvAll (t v : Nat) : List Nat → List Nat → (List Nat → Proc) → Proc
  | [],      acc, K => K acc
  | u :: us, acc, K => .inp (.d t u v) fun x => recvAll t v us (acc ++ [x]) K

/-- `vert G M k t v h`: vertex `v` with `k` rounds remaining, at round `t`, state `h`. -/
def vert (G : Graph) (M : Model) : Nat → Nat → Nat → Nat → Proc
  | 0,     _, _, _ => .nil
  | k + 1, t, v, h =>
    sendAll G M t v h (G.nbrs v) <|
      recvAll t v (G.nbrs v) [] fun msgs =>
        let h' := M.φ t h (M.agg t msgs)
        if k = 0 then
          .out (.q t v) 0 (.out (.o v) h' .nil)          -- final round: emit result
        else
          .out (.q t v) 0 (.inp (.g t v) fun _ => vert G M k (t + 1) v h')

def relay (t u v : Nat) : Proc := .inp (.c t u v) fun x => .out (.d t u v) x .nil

def Graph.edges (G : Graph) : List (Nat × Nat) :=
  G.verts.flatMap fun u => (G.nbrs u).map fun v => (u, v)

def ackAll (t : Nat) : List Nat → Proc → Proc
  | [],      K => K
  | v :: vs, K => .inp (.q t v) fun _ => ackAll t vs K

/-- Controller with `r` rounds remaining, at round `t`. -/
def ctrl (G : Graph) : Nat → Nat → Proc
  | 0,     _ => .nil
  | r + 1, t =>
    ackAll t G.verts <|
      if r = 0 then .nil
      else parAll ((G.verts.map fun v => .out (.g t v) 0 .nil) ++ [ctrl G r (t + 1)])

/-- The network `⟦G, M, L⟧` as a list of parallel components. -/
def network (G : Graph) (M : Model) (L : Nat) : List Proc :=
  (G.verts.map fun v => vert G M L 1 v (M.ι (G.vattr v))) ++
  ((List.range L).flatMap fun i => G.edges.map fun e => relay (i + 1) e.1 e.2) ++
  [ctrl G L 1]

/-! ### Executable τ-semantics -/

def flat : Proc → List Proc
  | .par p q => flat p ++ flat q
  | .nil     => []
  | p        => [p]

/-- First element on which `f` succeeds, with the remaining elements in order. -/
def pick {α β : Type} (f : α → Option β) : List α → Option (β × List α)
  | []      => none
  | x :: xs =>
    match f x with
    | some b => some (b, xs)
    | none   => (pick f xs).map fun (b, r) => (b, x :: r)

def isInp (ch : Chan) : Proc → Option (Nat → Proc)
  | .inp ch' k => if ch = ch' then some k else none
  | _          => none

/-- Scan for an output whose channel has a receiver among the other components
(`pre` = components already scanned). -/
def stepAux : List Proc → List Proc → Option (List Proc)
  | _,   []      => none
  | pre, x :: xs =>
    match x with
    | Proc.out ch v p =>
      match pick (isInp ch) (pre ++ xs) with
      | some (k, r) => some (r ++ flat p ++ flat (k v))
      | none        => stepAux (pre ++ [x]) xs
    | _ => stepAux (pre ++ [x]) xs

/-- One τ-step of a particular schedule. -/
def stepOnce (cs : List Proc) : Option (List Proc) := stepAux [] cs

/-- Run for at most `fuel` steps; returns the number of steps taken and the final soup. -/
def runCount : Nat → Nat → List Proc → Nat × List Proc
  | 0,        n, cs => (n, cs)
  | fuel + 1, n, cs =>
    match stepOnce cs with
    | none     => (n, cs)
    | some cs' => runCount fuel (n + 1) cs'

/-- Visible outputs `(v, h)` left in the soup. -/
def outputs (cs : List Proc) : List (Nat × Nat) :=
  cs.filterMap fun
    | .out (.o v) h .nil => some (v, h)
    | _                  => none

def isFinalOut : Proc → Bool
  | .out (.o _) _ .nil => true
  | _                  => false

/-- Every remaining component is a final output (no deadlock, nothing stuck). -/
def finished (cs : List Proc) : Bool := cs.all isFinalOut

end Mpnn
