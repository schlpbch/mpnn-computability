import Mpnn.Progress
/-!
# Value correctness

`valOf G M L ch` is the value that the MPNN semantics assigns to channel `ch`:
message channels carry `m_{u,v}^{(t)}`, acknowledgement/release channels carry `0`,
and the free channel `o v` carries `h_v^{(L)}`.

A term is *sound* (`Proc.Snd`) if every output sends the correct value of its channel
and every input continuation is sound when fed the correct value. Soundness is
preserved by every `Step` (a step passes the sender's value, which is the correct
one, to the receiver). The generated network is sound: this is the MPNN
correspondence (`snd_vert`). Hence, for every schedule, the final outputs are exactly
`h_v^{(L)}` (`network_correct`).
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

def valOf (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) : Chan → Val H Msg
  | .c t u v => .msg (M.μ t (hid G M (t - 1) u) (G.eattr u v))
  | .d t u v => .msg (M.μ t (hid G M (t - 1) u) (G.eattr u v))
  | .q _ _   => .unit
  | .g _ _   => .unit
  | .o v     => .st (hid G M L v)

def Proc.Snd (val : Chan → Val H Msg) : (Proc H Msg) → Prop
  | .nil        => True
  | .out ch w k => w = val ch ∧ k.Snd val
  | .inp ch k   => (k (val ch)).Snd val
  | .par p q    => p.Snd val ∧ q.Snd val

/-! ### The generated network is sound -/

theorem snd_sendAll (G : Graph XV XE) (M : Model XV XE H Msg A) (val : Chan → Val H Msg) (t v : Nat) (h : H) :
    ∀ (ns : List Nat) (K : (Proc H Msg)), (∀ u ∈ ns, Val.msg (M.μ t h (G.eattr v u)) = val (Chan.c t v u)) →
      K.Snd val → (sendAll G M t v h ns K).Snd val
  | [], K, _, hK => by simpa [sendAll] using hK
  | u :: us, K, hv, hK => by
    simp only [sendAll, Proc.Snd]
    exact ⟨hv u (by simp), snd_sendAll G M val t v h us K (fun w hw => hv w (by simp [hw])) hK⟩

theorem snd_recvAll (val : Chan → Val H Msg) (t v : Nat) :
    ∀ (ns : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)),
      (K (acc ++ ns.filterMap (fun u => (val (Chan.d t u v)).getMsg))).Snd val →
      (recvAll t v ns acc K).Snd val
  | [], acc, K, h => by simpa [recvAll] using h
  | u :: us, acc, K, h => by
    simp only [recvAll, Proc.Snd]
    apply snd_recvAll val t v us (acc ++ (val (Chan.d t u v)).getMsg.toList) K
    cases hg : (val (Chan.d t u v)).getMsg <;>
      simpa [List.filterMap_cons, hg, List.append_assoc] using h

theorem filterMap_msg {α : Type} (f : α → Msg) :
    ∀ l : List α, l.filterMap (fun u => (Val.msg (f u) : Val H Msg).getMsg) = l.map f
  | [] => rfl
  | x :: xs => by simp [List.filterMap_cons, Val.getMsg, filterMap_msg f xs]

theorem snd_vert (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) :
    ∀ k s v, s + k = L → (vert G M k (s + 1) v (hid G M s v)).Snd (valOf G M L)
  | 0, s, v, h => by simp [vert, Proc.Snd]
  | k + 1, s, v, h => by
    simp only [vert]
    apply snd_sendAll
    · intro u _; rfl
    · apply snd_recvAll
      simp only [List.nil_append]
      rw [show List.filterMap (fun u => (valOf G M L (Chan.d (s + 1) u v)).getMsg) (G.nbrs v)
          = (G.nbrs v).map (fun u => M.μ (s + 1) (hid G M s u) (G.eattr u v)) from
        filterMap_msg _ _]
      by_cases hk : k = 0
      · have hL : L = s + 1 := by omega
        subst hL
        simp [hk, Proc.Snd, valOf, hid]
      · have ih := snd_vert G M L k (s + 1) v (by omega)
        simp only [hk, ite_false, Proc.Snd]
        exact ⟨rfl, ih⟩

theorem snd_relay (G : Graph XV XE) (M : Model XV XE H Msg A) (L t u v : Nat) :
    (relay (H := H) (Msg := Msg) t u v).Snd (valOf G M L) := by
  simp [relay, Proc.Snd, valOf]

theorem snd_ackAll (val : Chan → Val H Msg) (t : Nat) :
    ∀ (vs : List Nat) (K : (Proc H Msg)), K.Snd val → (ackAll t vs K).Snd val
  | [], K, h => by simpa [ackAll] using h
  | v :: vs, K, h => by simpa [ackAll, Proc.Snd] using snd_ackAll val t vs K h

theorem snd_parAll (val : Chan → Val H Msg) :
    ∀ l : List (Proc H Msg), (∀ p ∈ l, p.Snd val) → (parAll l).Snd val
  | [], _ => by simp [parAll, Proc.Snd]
  | p :: ps, h => by
    simp only [parAll, Proc.Snd]
    exact ⟨h p (by simp), snd_parAll val ps (fun q hq => h q (by simp [hq]))⟩

theorem snd_ctrl (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) :
    ∀ r t, (ctrl (H := H) (Msg := Msg) G r t).Snd (valOf G M L)
  | 0, t => by simp [ctrl, Proc.Snd]
  | r + 1, t => by
    simp only [ctrl]
    apply snd_ackAll
    by_cases hr : r = 0
    · simp [hr, Proc.Snd]
    · simp only [hr, ite_false]
      apply snd_parAll
      intro p hp
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨v, _, rfl⟩ | rfl
      · simp [Proc.Snd, valOf]
      · exact snd_ctrl G M L r (t + 1)

theorem network_snd (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) :
    ∀ p ∈ network G M L, p.Snd (valOf G M L) := by
  intro p hp
  simp only [network, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with (⟨v, _, rfl⟩ | ⟨i, _, e, _, rfl⟩) | rfl
  · exact snd_vert G M L L 0 v (by omega)
  · exact snd_relay G M L _ _ _
  · exact snd_ctrl G M L L 1

/-! ### Soundness is preserved by steps -/

theorem flat_snd (val : Chan → Val H Msg) : ∀ p : (Proc H Msg), p.Snd val → ∀ q ∈ flat p, q.Snd val := by
  intro p; induction p with
  | nil => simp [flat]
  | out ch v k ih => intro h q hq; simp [flat] at hq; subst hq; exact h
  | inp ch k ih => intro h q hq; simp [flat] at hq; subst hq; exact h
  | par p q ihp ihq =>
    intro h r hr
    simp only [flat, List.mem_append] at hr
    simp only [Proc.Snd] at h
    rcases hr with hr | hr
    · exact ihp h.1 r hr
    · exact ihq h.2 r hr

theorem snd_step (val : Chan → Val H Msg) {cs cs' : List (Proc H Msg)} (hs : Step cs cs')
    (h : ∀ p ∈ cs, p.Snd val) : ∀ p ∈ cs', p.Snd val := by
  cases hs with
  | comm ch w p k rest h1 h2 =>
    intro q hq
    have hq' := h2.mem_iff.mp hq
    simp only [List.mem_append] at hq'
    have h1' : ∀ r ∈ (Proc.out ch w p :: Proc.inp ch k :: rest), r.Snd val :=
      fun r hr => h r (h1.mem_iff.mpr hr)
    have hout := h1' (Proc.out ch w p) (by simp)
    have hinp := h1' (Proc.inp ch k) (by simp)
    simp only [Proc.Snd] at hout hinp
    rcases hq' with (hq' | hq') | hq'
    · exact h1' q (by simp [hq'])
    · exact flat_snd val p hout.2 q hq'
    · rw [hout.1] at hq'
      exact flat_snd val _ hinp q hq'

theorem snd_steps (val : Chan → Val H Msg) {cs cs' : List (Proc H Msg)} (hs : Steps cs cs')
    (h : ∀ p ∈ cs, p.Snd val) : ∀ p ∈ cs', p.Snd val := by
  induction hs with
  | refl => exact h
  | head hst _ ih => exact ih (snd_step val hst h)

/-! ### Final outputs are never consumed and never invented -/

theorem steps_outs_sub {G : Graph XV XE} {N : Nat} {cs cs' : List (Proc H Msg)} (hs : Steps cs cs') (hp : Prog G N cs) :
    ∀ z ∈ cs'.flatMap Proc.outs, z ∈ cs.flatMap Proc.outs := by
  induction hs with
  | refl => intro z hz; exact hz
  | head hst hrest ih =>
    intro z hz
    have hz' := ih (prog_step hp hst) z hz
    obtain ⟨ch, p1, _, _⟩ := step_perm hst hp.1.1
    exact p1.mem_iff.mpr (List.mem_cons_of_mem _ hz')

theorem steps_o_mem {G : Graph XV XE} {N : Nat} {cs cs' : List (Proc H Msg)} (hs : Steps cs cs') (hp : Prog G N cs) (w : Nat)
    (hw : Chan.o w ∈ cs.flatMap Proc.outs) : Chan.o w ∈ cs'.flatMap Proc.outs := by
  induction hs with
  | refl => exact hw
  | head hst hrest ih =>
    refine ih (prog_step hp hst) ?_
    obtain ⟨ch, p1, p2, _⟩ := step_perm hst hp.1.1
    rcases List.mem_cons.mp (p1.mem_iff.mp hw) with h | h
    · exfalso
      have : ch ∈ _ := p2.mem_iff.mpr (List.mem_cons_self ..)
      exact hp.2.2.2 w (h ▸ this)
    · exact h

/-! ### Main correctness theorem -/

/-- **Value correctness and determinism of the result.** In every terminal configuration
reachable from the generated network (equivalently: at the end of every schedule),
the pending components are exactly one output `o_v⟨h_v^{(L)}⟩` per vertex. -/
theorem network_correct (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.Wfp) (hL : 1 ≤ L)
    {cs : List (Proc H Msg)} (hs : Steps (network G M L) cs) (ht : Terminal cs) :
    (∀ p ∈ cs, p = Proc.nil ∨
      ∃ w, w < G.n ∧ p = Proc.out (Chan.o w) (.st (hid G M L w)) Proc.nil) ∧
    (∀ v, v < G.n → Proc.out (Chan.o v) (.st (hid G M L v)) Proc.nil ∈ cs) := by
  have hP0 := network_prog G M L hG hL
  have hP := prog_steps hs hP0
  have hsnd := snd_steps (valOf G M L) hs (network_snd G M L)
  obtain ⟨hseq, -, -⟩ := network_deadlock_free G M L hG hL hs ht
  have hsub := steps_outs_sub hs hP0
  -- classification of every component
  have hclass : ∀ p ∈ cs, p = Proc.nil ∨
      ∃ w, p = Proc.out (Chan.o w) (.st (hid G M L w)) Proc.nil := by
    intro p hp
    have hs' := hseq p hp
    have hR := (hP.2.1 p hp)
    have hS := hsnd p hp
    cases p with
    | nil => exact Or.inl rfl
    | par a b => have := hR.2.1; simp [Proc.isPar] at this
    | inp ch k => simp [Proc.seq] at hs'
    | out ch v k =>
      by_cases hint : ch.internal = true
      · simp [Proc.seq, hint] at hs'
      · obtain ⟨w, rfl⟩ : ∃ w, ch = Chan.o w := by cases ch <;> simp_all [Chan.internal]
        have hk : k = Proc.nil := by
          have := hR.1; simp only [Proc.Reg] at this; exact this.1 w rfl
        subst hk
        simp only [Proc.Snd] at hS
        exact Or.inr ⟨w, by rw [hS.1]; rfl⟩
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases hclass p hp with h | ⟨w, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨w, ?_, h⟩
      have hmem : Chan.o w ∈ cs.flatMap Proc.outs :=
        List.mem_flatMap.mpr ⟨p, hp, by simp [h, Proc.outs]⟩
      have := hsub _ hmem
      rw [network_outs, mem_netOuts_o] at this
      exact this.2
  · intro v hv
    have h0 : Chan.o v ∈ (network G M L).flatMap Proc.outs := by
      rw [network_outs, mem_netOuts_o]; exact ⟨hL, hv⟩
    have h1 := steps_o_mem hs hP0 v h0
    obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp h1
    rcases hclass p hp with h | ⟨w, h⟩
    · subst h; simp [Proc.outs] at hvp
    · subst h
      simp only [Proc.outs, List.mem_cons] at hvp
      have : w = v := by
        rcases hvp with h | h
        · exact (Chan.o.inj h).symm
        · simp [Proc.outs] at h
      subst this
      exact hp

end Mpnn
