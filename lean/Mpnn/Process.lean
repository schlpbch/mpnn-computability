import Mpnn.Semantics
/-!
# VP-CCS fragment and translation (paper §4)

Values are the unit, messages and hidden states (`Val`). Input prefixes use
higher-order abstract syntax (`Val H Msg → Proc H Msg`), which avoids
variable binding/capture. `let` is evaluated in the meta-language, since it is a
deterministic local computation. A configuration is the parallel composition of
its components as a list ("soup"); restriction is implicit: every channel except
`o v` is internal.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

inductive Chan
  | c (t u v : Nat)   -- sender u → relay of (u,v), round t
  | d (t u v : Nat)   -- relay of (u,v) → receiver v
  | q (t v : Nat)     -- acknowledgement of v for round t
  | g (t v : Nat)     -- release of v after round t
  | o (v : Nat)       -- free output channel for the final state
  deriving DecidableEq

/-- Values passed on channels: the unit value `*`, a message, or a hidden state. -/
inductive Val (H Msg : Type)
  | unit
  | msg (m : Msg)
  | st (h : H)

def Val.getMsg : Val H Msg → Option Msg
  | .msg m => some m
  | _      => none

inductive Proc (H Msg : Type)
  | nil
  | out (ch : Chan) (val : Val H Msg) (k : Proc H Msg)
  | inp (ch : Chan) (k : Val H Msg → Proc H Msg)
  | par (p q : Proc H Msg)

instance : Inhabited (Proc H Msg) := ⟨.nil⟩

def parAll : List (Proc H Msg) → (Proc H Msg)
  | []      => .nil
  | p :: ps => .par p (parAll ps)

/-! ### Translation -/

def sendAll (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) :
    List Nat → (Proc H Msg) → (Proc H Msg)
  | [],      k => k
  | u :: us, k => .out (.c t v u) (.msg (M.μ t h (G.eattr v u))) (sendAll G M t v h us k)

def recvAll (t v : Nat) : List Nat → List Msg → (List Msg → (Proc H Msg)) → (Proc H Msg)
  | [],      acc, K => K acc
  | u :: us, acc, K => .inp (.d t u v) fun x => recvAll t v us (acc ++ x.getMsg.toList) K

/-- `vert G M k t v h`: vertex `v` with `k` rounds remaining, at round `t`, state `h`. -/
def vert (G : Graph XV XE) (M : Model XV XE H Msg A) : Nat → Nat → Nat → H → (Proc H Msg)
  | 0,     _, _, _ => .nil
  | k + 1, t, v, h =>
    sendAll G M t v h (G.nbrs v) <|
      recvAll t v (G.nbrs v) [] fun msgs =>
        let h' := M.φ t h (M.agg t msgs)
        if k = 0 then
          .out (.q t v) .unit (.out (.o v) (.st h') .nil)          -- final round: emit result
        else
          .out (.q t v) .unit (.inp (.g t v) fun _ => vert G M k (t + 1) v h')

def relay (t u v : Nat) : (Proc H Msg) := .inp (.c t u v) fun x => .out (.d t u v) x .nil

def Graph.edges (G : Graph XV XE) : List (Nat × Nat) :=
  G.verts.flatMap fun u => (G.nbrs u).map fun v => (u, v)

def ackAll (t : Nat) : List Nat → (Proc H Msg) → (Proc H Msg)
  | [],      K => K
  | v :: vs, K => .inp (.q t v) fun _ => ackAll t vs K

/-- Controller with `r` rounds remaining, at round `t`. -/
def ctrl (G : Graph XV XE) : Nat → Nat → (Proc H Msg)
  | 0,     _ => .nil
  | r + 1, t =>
    ackAll t G.verts <|
      if r = 0 then .nil
      else parAll ((G.verts.map fun v => .out (.g t v) .unit .nil) ++ [ctrl G r (t + 1)])

/-- The network `⟦G, M, L⟧` as a list of parallel components. -/
def network (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) : List (Proc H Msg) :=
  (G.verts.map fun v => vert G M L 1 v (M.ι (G.vattr v))) ++
  ((List.range L).flatMap fun i => G.edges.map fun e => relay (i + 1) e.1 e.2) ++
  [ctrl G L 1]

/-! ### Executable τ-semantics -/

def flat : (Proc H Msg) → List (Proc H Msg)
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

def isInp (ch : Chan) : (Proc H Msg) → Option (Val H Msg → (Proc H Msg))
  | .inp ch' k => if ch = ch' then some k else none
  | _          => none

/-- Scan for an output whose channel has a receiver among the other components
(`pre` = components already scanned). -/
def stepAux : List (Proc H Msg) → List (Proc H Msg) → Option (List (Proc H Msg))
  | _,   []      => none
  | pre, x :: xs =>
    match x with
    | Proc.out ch v p =>
      match pick (isInp ch) (pre ++ xs) with
      | some (k, r) => some (r ++ flat p ++ flat (k v))
      | none        => stepAux (pre ++ [x]) xs
    | _ => stepAux (pre ++ [x]) xs

/-- One τ-step of a particular schedule. -/
def stepOnce (cs : List (Proc H Msg)) : Option (List (Proc H Msg)) := stepAux [] cs

/-- Run for at most `fuel` steps; returns the number of steps taken and the final soup. -/
def runCount : Nat → Nat → List (Proc H Msg) → Nat × List (Proc H Msg)
  | 0,        n, cs => (n, cs)
  | fuel + 1, n, cs =>
    match stepOnce cs with
    | none     => (n, cs)
    | some cs' => runCount fuel (n + 1) cs'

/-- Visible outputs `(v, h)` left in the soup. -/
def outputs (cs : List (Proc H Msg)) : List (Nat × H) :=
  cs.filterMap fun
    | .out (.o v) (.st h) .nil => some (v, h)
    | _                  => none

def isFinalOut : (Proc H Msg) → Bool
  | .out (.o _) _ .nil => true
  | _                  => false

/-- Every remaining component is a final output (no deadlock, nothing stuck). -/
def finished (cs : List (Proc H Msg)) : Bool := cs.all isFinalOut

end Mpnn
