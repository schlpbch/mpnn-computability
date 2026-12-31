import Mpnn.Process
/-!
# Step relation over all schedules, and soundness of the executable scheduler

A configuration is a list of parallel components, *up to permutation*. `Step` fires any
output/input pair on the same channel, wherever they sit in the list. `Steps` is its
reflexive-transitive closure.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

inductive Step : List (Proc H Msg) → List (Proc H Msg) → Prop
  | comm {cs cs' : List (Proc H Msg)} (ch : Chan) (v : Val H Msg) (p : (Proc H Msg)) (k : Val H Msg → (Proc H Msg))
      (rest : List (Proc H Msg)) :
      List.Perm cs (Proc.out ch v p :: Proc.inp ch k :: rest) →
      List.Perm cs' (rest ++ flat p ++ flat (k v)) →
      Step cs cs'

inductive Steps : List (Proc H Msg) → List (Proc H Msg) → Prop
  | refl (cs : List (Proc H Msg)) : Steps cs cs
  | head {a b c : List (Proc H Msg)} : Step a b → Steps b c → Steps a c

/-- No step is possible. -/
def Terminal (cs : List (Proc H Msg)) : Prop := ∀ cs', ¬ Step cs cs'

theorem Step.perm_left {a a' b : List (Proc H Msg)} (h : List.Perm a a') : Step a' b → Step a b
  | .comm ch v p k rest h1 h2 => .comm ch v p k rest (h.trans h1) h2

/-! ### Soundness of the executable scheduler -/

theorem pick_perm {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (b : β) (r : List α),
      pick f l = some (b, r) → ∃ x, f x = some b ∧ List.Perm l (x :: r)
  | [], b, r, h => by simp [pick] at h
  | x :: xs, b, r, h => by
    unfold pick at h
    cases hx : f x with
    | some b' =>
      rw [hx] at h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨x, hx, List.Perm.refl _⟩
    | none =>
      rw [hx] at h
      cases hp : pick f xs with
      | none => rw [hp] at h; simp at h
      | some br =>
        obtain ⟨b', r'⟩ := br
        rw [hp] at h
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨y, hy, hperm⟩ := pick_perm f xs b' r' hp
        exact ⟨y, hy, (List.Perm.cons x hperm).trans (List.Perm.swap x y r').symm⟩

theorem stepAux_sound :
    ∀ (l pre : List (Proc H Msg)) (cs' : List (Proc H Msg)), stepAux pre l = some cs' → Step (pre ++ l) cs'
  | [], pre, cs', h => by simp [stepAux] at h
  | x :: xs, pre, cs', h => by
    have ih := stepAux_sound xs
    cases x with
    | out ch v p =>
      simp only [stepAux] at h
      cases hp : pick (isInp ch) (pre ++ xs) with
      | none =>
        rw [hp] at h
        simpa using ih (pre ++ [Proc.out ch v p]) cs' h
      | some kr =>
        obtain ⟨k, r⟩ := kr
        rw [hp] at h
        simp at h
        obtain ⟨y, hy, hperm⟩ := pick_perm _ _ _ _ hp
        cases y with
        | inp ch' k' =>
          simp [isInp] at hy
          obtain ⟨rfl, rfl⟩ := hy
          refine Step.comm ch v p k' r ?_ (by rw [← h, List.append_assoc])
          exact List.perm_middle.trans (List.Perm.cons _ hperm)
        | nil => simp [isInp] at hy
        | out _ _ _ => simp [isInp] at hy
        | par _ _ => simp [isInp] at hy
    | nil =>
      simp only [stepAux] at h
      simpa using ih (pre ++ [Proc.nil]) cs' h
    | inp ch k =>
      simp only [stepAux] at h
      simpa using ih (pre ++ [Proc.inp ch k]) cs' h
    | par p q =>
      simp only [stepAux] at h
      simpa using ih (pre ++ [Proc.par p q]) cs' h

theorem stepOnce_sound {cs cs' : List (Proc H Msg)} (h : stepOnce cs = some cs') : Step cs cs' := by
  simpa using stepAux_sound cs [] cs' h

theorem runCount_sound : ∀ (fuel n : Nat) (cs : List (Proc H Msg)), Steps cs (runCount fuel n cs).2
  | 0, n, cs => by simp [runCount]; exact Steps.refl _
  | fuel + 1, n, cs => by
    unfold runCount
    cases h : stepOnce cs with
    | none => exact Steps.refl _
    | some cs' => exact Steps.head (stepOnce_sound h) (runCount_sound fuel (n + 1) cs')

/-! ### Terminal configurations -/

/-- A configuration consisting only of final outputs has no step. -/
theorem finished_terminal {cs : List (Proc H Msg)} (h : finished cs = true) : Terminal cs := by
  intro cs' hs
  cases hs with
  | comm ch v p k rest h1 _ =>
    have hmem : Proc.inp ch k ∈ cs :=
      h1.symm.mem_iff.mp (by simp)
    have := List.all_eq_true.mp h _ hmem
    simp [isFinalOut] at this

end Mpnn
