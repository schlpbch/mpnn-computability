import Mpnn.Boundary
/-!
# Traces: exactly-once delivery, phase completion, barrier order

A `Run` is an execution that records, for every rendezvous, the channel and the value
communicated.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

inductive Run : List (Proc H Msg) → List (Chan × Val H Msg) → List (Proc H Msg) → Prop
  | refl (cs : List (Proc H Msg)) : Run cs [] cs
  | head {a b c : List (Proc H Msg)} {tr : List (Chan × Val H Msg)} (ch : Chan) (v : Val H Msg) (p : (Proc H Msg))
      (k : Val H Msg → (Proc H Msg)) (rest : List (Proc H Msg)) :
      List.Perm a (Proc.out ch v p :: Proc.inp ch k :: rest) →
      List.Perm b (rest ++ flat p ++ flat (k v)) →
      Run b tr c → Run a ((ch, v) :: tr) c

/-- The channels of a trace, in order. -/
def chans (tr : List (Chan × Val H Msg)) : List Chan := tr.map Prod.fst

theorem Run.steps {a c : List (Proc H Msg)} {tr : List (Chan × Val H Msg)} (h : Run a tr c) : Steps a c := by
  induction h with
  | refl => exact Steps.refl _
  | head ch v p k rest h1 h2 _ ih => exact Steps.head (Step.comm ch v p k rest h1 h2) ih

theorem steps_run {a c : List (Proc H Msg)} (h : Steps a c) : ∃ tr, Run a tr c := by
  induction h with
  | refl => exact ⟨[], Run.refl _⟩
  | head st _ ih =>
    obtain ⟨tr, r⟩ := ih
    cases st with
    | comm ch v p k rest h1 h2 => exact ⟨_, Run.head ch v p k rest h1 h2 r⟩

/-- Pending channels before a run are those communicated plus those still pending. -/
theorem run_perm {G : Graph XV XE} {N : Nat} {a c : List (Proc H Msg)} {tr : List (Chan × Val H Msg)} (h : Run a tr c) :
    Prog G N a →
    (a.flatMap Proc.outs).Perm (chans tr ++ c.flatMap Proc.outs) ∧
    (a.flatMap Proc.ins).Perm (chans tr ++ c.flatMap Proc.ins) := by
  induction h with
  | refl => intro _; exact ⟨List.Perm.refl _, List.Perm.refl _⟩
  | head ch v p k rest h1 h2 _ ih =>
    intro hP
    obtain ⟨po, pi⟩ := step_ch hP.1.1 h1 h2
    obtain ⟨io, ii⟩ := ih (prog_step hP (Step.comm ch v p k rest h1 h2))
    exact ⟨po.trans (List.Perm.cons ch io), pi.trans (List.Perm.cons ch ii)⟩

theorem run_values (val : Chan → Val H Msg) {a c : List (Proc H Msg)} {tr : List (Chan × Val H Msg)}
    (h : Run a tr c) : (∀ p ∈ a, p.Snd val) → ∀ e ∈ tr, e.2 = val e.1 := by
  induction h with
  | refl => intro _ e he; cases he
  | head ch v p k rest h1 h2 _ ih =>
    intro hs e he
    rcases List.mem_cons.1 he with rfl | he
    · have := hs _ (h1.mem_iff.2 (List.mem_cons_self))
      simp only [Proc.Snd] at this
      exact this.1
    · exact ih (snd_step val (Step.comm ch v p k rest h1 h2) hs) e he

theorem run_split : ∀ (t1 : List (Chan × Val H Msg)) {a c : List (Proc H Msg)} {e : Chan × Val H Msg}
    {t2 : List (Chan × Val H Msg)}, Run a (t1 ++ e :: t2) c →
    ∃ m m', Run a t1 m ∧ Run m [e] m' ∧ Run m' t2 c
  | [], a, c, e, t2, h => by
    simp only [List.nil_append] at h
    cases h with
    | head ch v p k rest h1 h2 r =>
      exact ⟨a, _, Run.refl a, Run.head ch v p k rest h1 h2 (Run.refl _), r⟩
  | x :: t1, a, c, e, t2, h => by
    simp only [List.cons_append] at h
    cases h with
    | head ch v p k rest h1 h2 r =>
      obtain ⟨m, m', r1, r2, r3⟩ := run_split t1 r
      exact ⟨m, m', Run.head ch v p k rest h1 h2 r1, r2, r3⟩

/-- The configuration at which a given channel of the trace is communicated. -/
theorem run_at {a c : List (Proc H Msg)} {tr : List (Chan × Val H Msg)} (h : Run a tr c) {z : Chan}
    (hz : z ∈ chans tr) :
    ∃ t1 t2 x p k rest m m', tr = t1 ++ (z, x) :: t2 ∧ Run a t1 m ∧
      List.Perm m (Proc.out z x p :: Proc.inp z k :: rest) ∧
      List.Perm m' (rest ++ flat p ++ flat (k x)) ∧ Run m' t2 c := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  obtain ⟨t1, t2, rfl⟩ := List.append_of_mem he
  obtain ⟨m, m', r1, r2, r3⟩ := run_split t1 h
  cases r2 with
  | head ch v p k rest h1 h2 r =>
    cases r with
    | refl => exact ⟨t1, t2, v, p, k, rest, m, _, rfl, r1, h1, h2, r3⟩

/-! ### Exactly-once delivery -/

theorem netIns_internal (G : Graph XV XE) (L : Nat) {z : Chan} (h : z ∈ netIns G L) :
    z.internal = true := by
  cases z with
  | o w => exact absurd h (not_mem_netIns_o G L w)
  | _ => rfl

theorem netIns_netOuts (G : Graph XV XE) (hG : G.Wf) (L : Nat) {z : Chan} (hi : z.internal = true) :
    z ∈ netOuts G L ↔ z ∈ netIns G L :=
  network_matched G hG L z (by intro v e; rw [e] at hi; simp [Chan.internal] at hi)

/-- **Exactly-once delivery.** The channels communicated in a complete run are, up to order,
exactly the internal channels of the network, each once. -/
theorem trace_perm (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {tr : List (Chan × Val H Msg)} {fin : List (Proc H Msg)} (hr : Run (network G M L) tr fin)
    (hT : Terminal fin) : (chans tr).Perm (netIns G L) := by
  have h := (run_perm hr (network_prog G M L hG hL)).2
  rw [(network_deadlock_free G M L hG hL hr.steps hT).2.1, network_ins, List.append_nil] at h
  exact h.symm

theorem trace_nodup (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {tr : List (Chan × Val H Msg)} {fin : List (Proc H Msg)} (hr : Run (network G M L) tr fin)
    (hT : Terminal fin) : (chans tr).Nodup :=
  (trace_perm G M L hG hL hr hT).nodup_iff.2 (netIns_nodup G hG.toWf.nodupNbrs L)

/-- Every value communicated is the one prescribed by the MPNN. -/
theorem trace_values (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat)
    {tr : List (Chan × Val H Msg)} {fin : List (Proc H Msg)} (hr : Run (network G M L) tr fin) :
    ∀ e ∈ tr, e.2 = valOf G M L e.1 :=
  run_values (valOf G M L) hr (network_snd G M L)

/-! ### Order of communications -/

/-- `y` occurs strictly before `z` in `l`. -/
def Before (l : List Chan) (y z : Chan) : Prop := ∃ t1 t2, l = t1 ++ z :: t2 ∧ y ∈ t1

theorem vertSeq_netIns (G : Graph XV XE) (M : Model XV XE H Msg A) (hG : G.Wf) (L w : Nat) (hw : w < G.n)
    {y : Chan} (hy : y ∈ vertSeq G L 1 w) (hi : y.internal = true) : y ∈ netIns G L := by
  rcases mem_vertSeq_sub G M L 1 w y hy with h | h
  · refine (netIns_netOuts G hG L hi).1 ?_
    simp only [netOuts, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨w, by simpa [Graph.verts] using hw, h⟩)
  · simp only [netIns, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨w, by simpa [Graph.verts] using hw, h⟩)

/-- When a channel of vertex `w`'s thread is communicated, no earlier channel of that thread
is still pending. -/
theorem thread_order_step (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) {m : List (Proc H Msg)}
    (hP : Prog G G.n m) (hS : ShapeOK G L m) {z : Chan} {x : Val H Msg} {p : (Proc H Msg)} {k : Val H Msg → (Proc H Msg)}
    (hO : Proc.out z x p ∈ m) (hI : Proc.inp z k ∈ m) {w : Nat} (hw : w < G.n) {y : Chan}
    (hyS : y ∈ vertSeq G L 1 w) (hzS : z ∈ vertSeq G L 1 w) (hyi : y.internal = true)
    (hzi : z.internal = true) (hlt : RL G G.n y z) : y ∉ m.flatMap Proc.outs := by
  intro hy
  have hcase := (vs_cases G M hG.toWf L 1 w hw y hyS hyi).2
  have hloc : ∃ Y, Y ∈ m ∧ y ∈ Y.seq ∧ ∃ w', IsV G L w' Y := by
    rcases hcase with ⟨s, u, e⟩ | ⟨s, e⟩ | ⟨s, u, e⟩ | ⟨s, e⟩
    · obtain ⟨Y, hYm, hY⟩ := List.mem_flatMap.1 hy
      exact ⟨Y, hYm, outs_seq Y _ hY hyi, locate_out G L (hS Y hYm) hY
        (by intro _ _ e'; rw [e] at e'; cases e') (by intro _ _ _ e'; rw [e] at e'; cases e')⟩
    · obtain ⟨Y, hYm, hY⟩ := List.mem_flatMap.1 hy
      exact ⟨Y, hYm, outs_seq Y _ hY hyi, locate_out G L (hS Y hYm) hY
        (by intro _ _ e'; rw [e] at e'; cases e') (by intro _ _ _ e'; rw [e] at e'; cases e')⟩
    · obtain ⟨Y, hYm, hY⟩ := List.mem_flatMap.1 ((hP.2.2.1 _ hyi).1 hy)
      exact ⟨Y, hYm, ins_seq Y _ hY hyi, locate_in G L (hS Y hYm) hY
        (by intro _ _ e'; rw [e] at e'; cases e') (by intro _ _ _ e'; rw [e] at e'; cases e')⟩
    · obtain ⟨Y, hYm, hY⟩ := List.mem_flatMap.1 ((hP.2.2.1 _ hyi).1 hy)
      exact ⟨Y, hYm, ins_seq Y _ hY hyi, locate_in G L (hS Y hYm) hY
        (by intro _ _ e'; rw [e] at e'; cases e') (by intro _ _ _ e'; rw [e] at e'; cases e')⟩
  obtain ⟨Y, hYm, hyY, w', hw', hpl, pre, l, htr, hpre⟩ := hloc
  have hseq := tr_seq Y l htr
  rw [hseq] at hyY
  have hyS' : y ∈ vertSeq G L 1 w' := by rw [← hpre]; exact List.mem_append_right _ hyY
  have hww : w' = w := by
    have h1 := (vs_cases G M hG.toWf L 1 w' hw' y hyS' hyi).2
    rcases hcase with ⟨s, u, e⟩ | ⟨s, e⟩ | ⟨s, u, e⟩ | ⟨s, e⟩ <;>
      rcases h1 with ⟨_, _, e'⟩ | ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, e'⟩ <;>
      rw [e] at e' <;> first | (cases e'; rfl) | cases e'
  rw [hww] at hpre
  have hpw : (pre ++ l).Pairwise (RL G G.n) := by
    rw [hpre]; exact vertSeq_pw G w G.n hw (hG.nodup w) (nbrs_length_le hG.toWf w) L 1
  rw [List.pairwise_append] at hpw
  obtain ⟨_, hl, hcross⟩ := hpw
  have hzl : z ∈ l := by
    rw [← hpre, List.mem_append] at hzS
    rcases hzS with h | h
    · exact absurd (hcross _ h _ hyY) (Nat.lt_asymm hlt)
    · exact h
  have hne : y ≠ z := by intro e; rw [e] at hlt; exact Nat.lt_irrefl _ hlt
  rw [← hseq] at hzl
  rcases seq_sub Y _ hzl with h | h
  · have e : Y = Proc.out z x p :=
      flatMap_unique Proc.outs m hP.1.2.1 _ hYm _ hO _ h (by simp [Proc.outs])
    rw [e] at hseq
    simp [Proc.seq, hzi] at hseq
    rw [← hseq] at hl hyY
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 hyY with e' | h'
    · exact hne e'
    · exact Nat.lt_asymm hlt (hl.1 _ h')
  · have e : Y = Proc.inp z k :=
      flatMap_unique Proc.ins m hP.1.2.2 _ hYm _ hI _ h (by simp [Proc.ins])
    rw [e] at hseq
    simp [Proc.seq] at hseq
    rw [← hseq] at hl hyY
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 hyY with e' | h'
    · exact hne e'
    · exact Nat.lt_asymm hlt (hl.1 _ h')

/-- **Program order.** In every complete run, the communications of a vertex thread occur in
the order of its program text. -/
theorem thread_order (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {tr : List (Chan × Val H Msg)} {fin : List (Proc H Msg)} (hr : Run (network G M L) tr fin)
    (hT : Terminal fin) {w : Nat} (hw : w < G.n) {y z : Chan}
    (hyS : y ∈ vertSeq G L 1 w) (hzS : z ∈ vertSeq G L 1 w) (hyi : y.internal = true)
    (hzi : z.internal = true) (hlt : RL G G.n y z) : Before (chans tr) y z := by
  have hperm := trace_perm G M L hG hL hr hT
  have hz : z ∈ chans tr := hperm.mem_iff.2 (vertSeq_netIns G M hG.toWf L w hw hzS hzi)
  obtain ⟨t1, t2, x, p, k, rest, m, m', rfl, r1, h1, h2, r3⟩ := run_at hr hz
  have hP0 := network_prog G M L hG hL
  have hPm := prog_steps r1.steps hP0
  have hSm := shape_steps G L hG.pos r1.steps (network_shape G M L hG hL)
  have hO : Proc.out z x p ∈ m := h1.mem_iff.2 (by simp)
  have hI : Proc.inp z k ∈ m := h1.mem_iff.2 (by simp)
  have hnot := thread_order_step G M L hG hPm hSm hO hI hw hyS hzS hyi hzi hlt
  have hy0 : y ∈ (network G M L).flatMap Proc.outs := by
    rw [network_outs]
    exact (netIns_netOuts G hG.toWf L hyi).2 (vertSeq_netIns G M hG.toWf L w hw hyS hyi)
  have := (run_perm r1 hP0).1.mem_iff.1 hy0
  rcases List.mem_append.1 this with h | h
  · exact ⟨chans t1, chans t2, by simp [chans], h⟩
  · exact absurd h hnot

/-- **Barrier correctness / round isolation.** In every complete run, every communication of a
round `≤ t` other than the releases `g t` precedes every release `g t` and every communication
of a later round. -/
theorem round_order (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {t : Nat} (ht : 1 ≤ t) (htL : t < L)
    {tr : List (Chan × Val H Msg)} {fin : List (Proc H Msg)} (hr : Run (network G M L) tr fin)
    (hT : Terminal fin) {y z : Chan} (hy : y ∈ chans tr) (hz : z ∈ chans tr)
    (hyt : y.tk ≤ 4 * t + 2) (hzt : 4 * t + 3 ≤ z.tk) : Before (chans tr) y z := by
  have hn := hG.pos
  have hperm := trace_perm G M L hG hL hr hT
  have hq : Chan.q t (G.n - 1) ∈ chans tr :=
    hperm.mem_iff.2 ((mem_netIns_q G L t _).2 ⟨ht, by omega, by omega⟩)
  obtain ⟨t1, t2, x, p, k, rest, m, m', rfl, r1, h1, h2, r3⟩ := run_at hr hq
  have hP0 := network_prog G M L hG hL
  have hPm := prog_steps r1.steps hP0
  have hSm := shape_steps G L hn r1.steps (network_shape G M L hG hL)
  have hpo := (run_perm r1 hP0).1
  rw [network_outs] at hpo
  have hO : Proc.out (Chan.q t (G.n - 1)) x p ∈ m := h1.mem_iff.2 (by simp)
  have hI : Proc.inp (Chan.q t (G.n - 1)) k ∈ m := h1.mem_iff.2 (by simp)
  have hX : ∃ r, r + t = L ∧ CF (H := H) (Msg := Msg) G r t (G.n - 1) ∈ m := by
    rcases hSm _ hI with ⟨r', t', j', e, hrt', _, hj'⟩ | ⟨t', w, e, _⟩ | ⟨t', u, w, e⟩ |
      ⟨t', u, w, x, e⟩ | ⟨w, _, hpl, _⟩
    · have e' := e
      rw [CF_inp G hj'] at e'
      injection e' with e1 _
      injection e1 with e2 e3
      subst e2; subst e3
      exact ⟨r', hrt', by rw [← e]; exact hI⟩
    · cases e
    · simp [relay] at e
    · cases e
    · exact absurd rfl hpl.1
  obtain ⟨r, hrt, hX⟩ := hX
  have hsub : ∀ z ∈ m.flatMap Proc.outs, z ∈ netOuts G L :=
    fun z hz => hpo.mem_iff.2 (List.mem_append_right _ hz)
  have hA : AtAck G L t r m := ⟨hG, hrt, ht, by omega, hPm, hSm, hsub, ⟨x, p, hO⟩, hX⟩
  have hyi := netIns_internal G L (hperm.mem_iff.1 hy)
  have hzi := netIns_internal G L (hperm.mem_iff.1 hz)
  have hyN := (netIns_netOuts G hG.toWf L hyi).2 (hperm.mem_iff.1 hy)
  have hzN := (netIns_netOuts G hG.toWf L hzi).2 (hperm.mem_iff.1 hz)
  have hnd : (chans t1 ++ m.flatMap Proc.outs).Nodup :=
    hpo.nodup_iff.1 (netOuts_nodup G hG.toWf.nodupNbrs L)
  rw [List.nodup_append] at hnd
  -- `z` is still pending at `m`, hence communicated after the last ack
  have hzm : z ∈ m.flatMap Proc.outs := (hA.pending M z hzi).2 ⟨hzN, Or.inr hzt⟩
  have hz1 : z ∉ chans t1 := fun h => hnd.2.2 z h z hzm rfl
  have hzq : z ≠ Chan.q t (G.n - 1) := by
    intro e; rw [e, tk_q] at hzt; omega
  have hz2 : z ∈ chans t2 := by
    have : z ∈ chans t1 ++ Chan.q t (G.n - 1) :: chans t2 := by simpa [chans] using hz
    rcases List.mem_append.1 this with h | h
    · exact absurd h hz1
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h hzq
      · exact h
  obtain ⟨s1, s2, hs⟩ := List.append_of_mem hz2
  refine ⟨chans t1 ++ Chan.q t (G.n - 1) :: s1, s2, by
    rw [show chans (t1 ++ (Chan.q t (G.n - 1), x) :: t2)
      = chans t1 ++ Chan.q t (G.n - 1) :: chans t2 by simp [chans], hs]
    simp, ?_⟩
  -- `y` is communicated no later than the last ack
  rcases List.mem_append.1 (hpo.mem_iff.1 hyN) with h | h
  · exact List.mem_append_left _ h
  · rcases ((hA.pending M y hyi).1 h).2 with e | e
    · rw [e]; simp
    · omega

/-! ### Phase completion -/

/-- **Send-phase completion.** Vertex `v` acknowledges round `t` only after all its round-`t`
messages have been sent. -/
theorem send_before_ack (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {tr : List (Chan × Val H Msg)} {fin : List (Proc H Msg)} (hr : Run (network G M L) tr fin)
    (hT : Terminal fin) {t v u : Nat} (ht : 1 ≤ t) (htL : t ≤ L) (hv : v < G.n)
    (hu : u ∈ G.nbrs v) : Before (chans tr) (Chan.c t v u) (Chan.q t v) :=
  thread_order G M L hG hL hr hT hv
    (vertSeq_of_outs G M L 1 v _ ((mem_vertOuts G v L 1 _).2
      (Or.inl ⟨t, u, ht, by omega, hu, rfl⟩)) rfl)
    (vertSeq_of_outs G M L 1 v _ ((mem_vertOuts G v L 1 _).2
      (Or.inr (Or.inl ⟨t, ht, by omega, rfl⟩))) rfl)
    rfl rfl (rl_of_tk (by rw [tk_c, tk_q]; omega) (tie_lt hG.toWf hu))

/-- **Receive-phase completion.** Vertex `v` acknowledges round `t` only after it has received
all its round-`t` messages. -/
theorem recv_before_ack (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {tr : List (Chan × Val H Msg)} {fin : List (Proc H Msg)} (hr : Run (network G M L) tr fin)
    (hT : Terminal fin) {t v u : Nat} (ht : 1 ≤ t) (htL : t ≤ L) (hv : v < G.n)
    (hu : u ∈ G.nbrs v) : Before (chans tr) (Chan.d t u v) (Chan.q t v) :=
  thread_order G M L hG hL hr hT hv
    (vertSeq_of_ins G M L 1 v _ ((mem_vertIns G v L 1 _).2
      (Or.inl ⟨t, u, ht, by omega, hu, rfl⟩)) rfl)
    (vertSeq_of_outs G M L 1 v _ ((mem_vertOuts G v L 1 _).2
      (Or.inr (Or.inl ⟨t, ht, by omega, rfl⟩))) rfl)
    rfl rfl (rl_of_tk (by rw [tk_d, tk_q]; omega) (tie_lt hG.toWf hu))

/-! ### Communication count -/

theorem length_flatMap_affine {α β γ : Type} (g : α → List β) (h : α → List γ) (a b : Nat) :
    ∀ l : List α, (∀ x ∈ l, (g x).length = a * (h x).length + b) →
      (l.flatMap g).length = a * (l.flatMap h).length + l.length * b
  | [], _ => by simp
  | x :: xs, hx => by
    have ih := length_flatMap_affine g h a b xs (fun y hy => hx y (by simp [hy]))
    have h0 := hx x (by simp)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, h0, Nat.mul_add,
      Nat.succ_mul]
    omega

theorem vertIns_length (G : Graph XV XE) (v : Nat) :
    ∀ k t, (vertIns G k t v).length = k * (G.nbrs v).length + (k - 1)
  | 0, t => by simp [vertIns]
  | k + 1, t => by
    simp only [vertIns]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ite_false, List.length_append, List.length_map, List.length_cons,
        vertIns_length G v k (t + 1), Nat.succ_mul]
      omega

theorem ctrlIns_length (G : Graph XV XE) : ∀ r t, (ctrlIns G r t).length = r * G.n
  | 0, t => by simp [ctrlIns]
  | r + 1, t => by
    simp only [ctrlIns]
    by_cases hr : r = 0
    · simp [hr, Graph.verts]
    · simp only [hr, ite_false, List.length_append, List.length_map, ctrlIns_length G r (t + 1),
        Nat.succ_mul, Graph.verts, List.length_range]
      omega

/-- Number of internal channels: two per directed edge and round, one acknowledgement per
vertex and round, one release per vertex and non-final round. -/
theorem netIns_length (G : Graph XV XE) (L : Nat) :
    (netIns G L).length = 2 * (L * G.edges.length) + L * G.n + (L - 1) * G.n := by
  have h1 : (G.verts.flatMap fun v => vertIns G L 1 v).length
      = L * G.edges.length + G.n * (L - 1) := by
    have := length_flatMap_affine (fun v => vertIns G L 1 v)
      (fun u => (G.nbrs u).map fun v => (u, v)) L (L - 1) G.verts
      (fun x _ => by simp [vertIns_length])
    simpa [Graph.edges, Graph.verts] using this
  have h2 : ((List.range L).flatMap fun i => G.edges.map fun e => Chan.c (i + 1) e.1 e.2).length
      = L * G.edges.length := by
    have := length_flatMap_affine (fun i : Nat => G.edges.map fun e => Chan.c (i + 1) e.1 e.2)
      (fun _ : Nat => ([] : List Unit)) 0 G.edges.length (List.range L) (fun x _ => by simp)
    simpa using this
  simp only [netIns, List.length_append, h1, h2, ctrlIns_length]
  have : G.n * (L - 1) = (L - 1) * G.n := Nat.mul_comm _ _
  omega

/-- **Communication count.** Every complete run performs exactly
`2·L·|E⃗| + L·n + (L-1)·n` rendezvous. -/
theorem trace_length (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {tr : List (Chan × Val H Msg)} {fin : List (Proc H Msg)} (hr : Run (network G M L) tr fin)
    (hT : Terminal fin) :
    tr.length = 2 * (L * G.edges.length) + L * G.n + (L - 1) * G.n := by
  have := (trace_perm G M L hG hL hr hT).length_eq
  rw [netIns_length] at this
  simpa [chans] using this

end Mpnn
