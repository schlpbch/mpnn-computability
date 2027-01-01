import Mpnn.Trace
/-!
# Syntactic round boundaries

An explicit table of all residuals of a vertex process, with exact values, preserved by
every step. At round boundary `t` the residual of vertex `v` is literally
`g_v^t(x).V_v^{t+1}(h_v^{(t)})`.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-- Continuation of vertex `v` after the receives of round `t`; `k` rounds remain afterwards. -/
def vK (G : Graph XV XE) (M : Model XV XE H Msg A) (k t v : Nat) (h : H) : List Msg → (Proc H Msg) := fun msgs =>
  let h' := M.φ t h (M.agg t msgs)
  if k = 0 then
    .out (.q t v) .unit (.out (.o v) (.st h') .nil)
  else
    .out (.q t v) .unit (.inp (.g t v) fun _ => vert G M k (t + 1) v h')

/-- The receive phase of round `s+1` of vertex `v`. -/
def vrest (G : Graph XV XE) (M : Model XV XE H Msg A) (k s v : Nat) : (Proc H Msg) :=
  recvAll (s + 1) v (G.nbrs v) [] (vK G M k (s + 1) v (hid G M s v))

/-- The value vertex `v` receives from `u` in round `s+1`. -/
def dval (G : Graph XV XE) (M : Model XV XE H Msg A) (_L s v : Nat) (u : Nat) : Msg :=
  M.μ (s + 1) (hid G M s u) (G.eattr u v)

theorem vert_succ (G : Graph XV XE) (M : Model XV XE H Msg A) (k s v : Nat) :
    vert G M (k + 1) (s + 1) v (hid G M s v)
      = sendAll G M (s + 1) v (hid G M s v) (G.nbrs v) (vrest G M k s v) := rfl

theorem vK_done (G : Graph XV XE) (M : Model XV XE H Msg A) (L k s v : Nat) :
    vK G M k (s + 1) v (hid G M s v) ((G.nbrs v).map (dval G M L s v)) =
      if k = 0 then Proc.out (Chan.q (s + 1) v) .unit (Proc.out (Chan.o v) (.st (hid G M (s + 1) v)) Proc.nil)
      else Proc.out (Chan.q (s + 1) v) .unit
        (Proc.inp (Chan.g (s + 1) v) fun _ => vert G M k (s + 2) v (hid G M (s + 1) v)) := by
  have e : dval G M L s v = fun u => M.μ (s + 1) (hid G M s u) (G.eattr u v) := by
    funext u; rfl
  by_cases hk : k = 0 <;> simp [vK, hk, e, hid]

/-- All residuals of vertex `v`'s process. -/
inductive VForm (G : Graph XV XE) (M : Model XV XE H Msg A) (L v : Nat) : (Proc H Msg) → Prop
  | send (k s : Nat) (pre : List Nat) (u : Nat) (us : List Nat) :
      s + 1 + k = L → pre ++ u :: us = G.nbrs v →
      VForm G M L v (Proc.out (Chan.c (s + 1) v u) (.msg (M.μ (s + 1) (hid G M s v) (G.eattr v u)))
        (sendAll G M (s + 1) v (hid G M s v) us (vrest G M k s v)))
  | recv (k s : Nat) (pre : List Nat) (u : Nat) (us : List Nat) :
      s + 1 + k = L → pre ++ u :: us = G.nbrs v →
      VForm G M L v (Proc.inp (Chan.d (s + 1) u v) fun x =>
        recvAll (s + 1) v us (pre.map (dval G M L s v) ++ x.getMsg.toList) (vK G M k (s + 1) v (hid G M s v)))
  | ackLast (s : Nat) : s + 1 = L →
      VForm G M L v (Proc.out (Chan.q (s + 1) v) .unit
        (Proc.out (Chan.o v) (.st (hid G M (s + 1) v)) Proc.nil))
  | ack (k s : Nat) : s + 1 + k = L → k ≠ 0 →
      VForm G M L v (Proc.out (Chan.q (s + 1) v) .unit
        (Proc.inp (Chan.g (s + 1) v) fun _ => vert G M k (s + 2) v (hid G M (s + 1) v)))
  | wait (k s : Nat) : s + 1 + k = L → k ≠ 0 →
      VForm G M L v (Proc.inp (Chan.g (s + 1) v) fun _ =>
        vert G M k (s + 2) v (hid G M (s + 1) v))
  | fin : VForm G M L v (Proc.out (Chan.o v) (.st (hid G M L v)) Proc.nil)

theorem vform_flat {G : Graph XV XE} {M : Model XV XE H Msg A} {L v : Nat} {p : (Proc H Msg)} (h : VForm G M L v p) :
    flat p = [p] := by
  cases h <;> rfl

theorem recv_table (G : Graph XV XE) (M : Model XV XE H Msg A) (L v k s : Nat) (hk : s + 1 + k = L) :
    ∀ (us pre : List Nat), pre ++ us = G.nbrs v →
      VForm G M L v (recvAll (s + 1) v us (pre.map (dval G M L s v))
        (vK G M k (s + 1) v (hid G M s v)))
  | [], pre, h => by
    simp only [List.append_nil] at h
    simp only [recvAll]
    rw [h, vK_done]
    by_cases hk0 : k = 0
    · simp only [hk0, ite_true]; exact VForm.ackLast s (by omega)
    · simp only [hk0, ite_false]; exact VForm.ack k s hk hk0
  | u :: us, pre, h => by
    simp only [recvAll]; exact VForm.recv k s pre u us hk h

theorem send_table (G : Graph XV XE) (M : Model XV XE H Msg A) (L v k s : Nat) (hk : s + 1 + k = L) :
    ∀ (us pre : List Nat), pre ++ us = G.nbrs v →
      VForm G M L v (sendAll G M (s + 1) v (hid G M s v) us (vrest G M k s v))
  | [], pre, _ => by
    simp only [sendAll]
    exact recv_table G M L v k s hk (G.nbrs v) [] (by simp)
  | u :: us, pre, h => by
    simp only [sendAll]; exact VForm.send k s pre u us hk h

theorem vert_table (G : Graph XV XE) (M : Model XV XE H Msg A) (L v k s : Nat) (hk : s + 1 + k = L) :
    VForm G M L v (vert G M (k + 1) (s + 1) v (hid G M s v)) := by
  rw [vert_succ]; exact send_table G M L v k s hk (G.nbrs v) [] (by simp)

/-- Residuals that do not belong to a vertex. -/
def NonV (G : Graph XV XE) (L : Nat) (p : (Proc H Msg)) : Prop :=
  (∃ r t j, p = CF (H := H) (Msg := Msg) G r t j ∧ r + t = L ∧ 1 ≤ t ∧ j < G.n) ∨
  (∃ t v, p = Proc.out (Chan.g t v) .unit Proc.nil ∧ 1 ≤ t ∧ t < L ∧ v < G.n) ∨
  (∃ t u v, p = relay (H := H) (Msg := Msg) t u v) ∨
  (∃ t u v x, p = Proc.out (Chan.d t u v) x Proc.nil)

def VOK (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (cs : List (Proc H Msg)) : Prop :=
  ∀ p ∈ cs, NonV G L p ∨ ∃ v, VForm G M L v p

theorem network_vok (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L) :
    VOK G M L (network G M L) := by
  intro p hp
  simp only [network, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with (⟨v, hv, rfl⟩ | ⟨i, _, e, _, rfl⟩) | rfl
  · obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    exact Or.inr ⟨v, vert_table G M (k + 1) v k 0 (by omega)⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))
  · obtain ⟨r, rfl⟩ : ∃ r, L = r + 1 := ⟨L - 1, by omega⟩
    rw [ctrl_succ]
    exact Or.inl (Or.inl ⟨r, 1, 0, rfl, by omega, Nat.le_refl _, hG.pos⟩)

theorem vok_step (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hn : 0 < G.n) {cs cs' : List (Proc H Msg)}
    (hsnd : ∀ p ∈ cs, p.Snd (valOf G M L)) (hs : VOK G M L cs) (st : Step cs cs') :
    VOK G M L cs' := by
  cases st with
  | comm ch v p k rest hc hc' =>
    have hmem : ∀ x, x ∈ cs' → x ∈ rest ∨ x ∈ flat p ∨ x ∈ flat (k v) := by
      intro x hx
      have := (hc'.mem_iff).1 hx
      simpa [or_assoc] using this
    have ho : Proc.out ch v p ∈ cs := hc.mem_iff.2 (by simp)
    have hi : Proc.inp ch k ∈ cs := hc.mem_iff.2 (by simp)
    have hval : v = valOf G M L ch := by
      have := hsnd _ ho
      simp only [Proc.Snd] at this
      exact this.1
    intro x hx
    rcases hmem x hx with hr | hp | hk
    · exact hs x (hc.mem_iff.2 (by simp [hr]))
    · rcases hs _ ho with (⟨r, t, j, h, _, _, hj⟩ | ⟨t, w, h, _⟩ | ⟨t, u, w, h⟩ |
        ⟨t, u, w, y, h⟩) | ⟨w, hV⟩
      · rw [CF_inp G hj] at h; cases h
      · injection h with _ _ hp'; subst hp'; simp [flat] at hp
      · simp [relay] at h
      · injection h with _ _ hp'; subst hp'; simp [flat] at hp
      · have key : p = Proc.nil ∨ VForm G M L w p := by
          cases hV with
          | send k' s pre u us hk' hpre =>
            right
            cases us with
            | nil =>
              simp only [sendAll]
              exact recv_table G M L w k' s hk' (G.nbrs w) [] (by simp)
            | cons u' us' =>
              exact send_table G M L w k' s hk' (u' :: us') (pre ++ [u]) (by simp [← hpre])
          | ackLast s hs' => right; rw [hs']; exact VForm.fin
          | ack k' s hk' hk0 => right; exact VForm.wait k' s hk' hk0
          | fin => left; rfl
        rcases key with rfl | hV'
        · simp [flat] at hp
        · rw [vform_flat hV'] at hp
          simp at hp; subst hp
          exact Or.inr ⟨w, hV'⟩
    · rcases hs _ hi with (⟨r, t, j, h, hrt, ht, hj⟩ | ⟨t, w, h, _⟩ | ⟨t, u, w, h⟩ |
        ⟨t, u, w, y, h⟩) | ⟨w, hV⟩
      · rw [CF_inp G hj] at h
        injection h with e1 e2; subst e2
        by_cases hj1 : j + 1 < G.n
        · rw [CF_inp G hj1] at hk
          simp [flat] at hk; subst hk
          exact Or.inl (Or.inl ⟨r, t, j + 1, (CF_inp G hj1).symm, hrt, ht, hj1⟩)
        · have : j + 1 = G.n := by omega
          rw [this, CF_last] at hk
          exact Or.inl (flat_Kc G hn hrt ht x hk |>.elim
            (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)))
      · cases h
      · simp only [relay] at h
        injection h with e1 e2; subst e2
        simp [flat] at hk; subst hk
        exact Or.inl (Or.inr (Or.inr (Or.inr ⟨t, u, w, v, rfl⟩)))
      · cases h
      · have key : VForm G M L w (k v) := by
          cases hV with
          | recv k' s pre u us hk' hpre =>
            have e : pre.map (dval G M L s w) ++ v.getMsg.toList
                = (pre ++ [u]).map (dval G M L s w) := by
              rw [hval]; simp [dval, valOf, Val.getMsg]
            show VForm G M L w
              (recvAll (s + 1) w us (pre.map (dval G M L s w) ++ v.getMsg.toList) _)
            rw [e]
            exact recv_table G M L w k' s hk' us (pre ++ [u]) (by simp [← hpre])
          | wait k' s hk' hk0 =>
            obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
            exact vert_table G M L w k'' (s + 1) (by omega)
        rw [vform_flat key] at hk
        simp at hk; subst hk
        exact Or.inr ⟨w, key⟩

theorem vok_steps (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hn : 0 < G.n) {cs cs' : List (Proc H Msg)}
    (st : Steps cs cs') (hsnd : ∀ p ∈ cs, p.Snd (valOf G M L)) (hs : VOK G M L cs) :
    VOK G M L cs' := by
  induction st with
  | refl => exact hs
  | head h _ ih => exact ih (snd_step _ h hsnd) (vok_step G M L hn hsnd hs h)

/-! ### The syntactic round boundary -/

theorem tk_le_of_rl {G : Graph XV XE} {N : Nat} {a b : Chan} (h : RL G N a b) (hb : b.tie G < N) : a.tk ≤ b.tk := by
  apply Classical.byContradiction
  intro hn
  have h1 : (b.tk + 1) * N ≤ a.tk * N := Nat.mul_le_mul_right N (by omega)
  unfold RL Chan.rk at h
  rw [Nat.succ_mul] at h1
  omega

/-- If a rank-ordered component with head channel `ch` still contains `g t v`, then `ch` is that
release or has no larger round/kind key. -/
theorem head_bound {G : Graph XV XE} {N : Nat} {Y : (Proc H Msg)} {ch : Chan} {rest : List Chan} {t v : Nat}
    (hs : Y.seq.Pairwise (RL G N)) (hseq : Y.seq = ch :: rest) (hv : v < N)
    (hm : Chan.g t v ∈ Y.seq) : ch = Chan.g t v ∨ (Chan.g t v ∈ rest ∧ ch.tk ≤ 4 * t + 3) := by
  rw [hseq] at hs hm
  rw [List.pairwise_cons] at hs
  rcases List.mem_cons.1 hm with e | h
  · exact Or.inl e.symm
  · exact Or.inr ⟨h, by have := tk_le_of_rl (hs.1 _ h) hv; rwa [tk_g] at this⟩

/-- **Round-boundary correspondence, syntactic form.** For `1 ≤ t < L`, every complete run
passes through a configuration in which the pending internal channels are exactly the
releases of round `t` and the channels of later rounds, and in which the process of every
vertex `v` is literally `g_v^t(x).V_v^{t+1}(h_v^{(t)})`. -/
theorem network_boundary_syntactic (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {t : Nat} (ht : 1 ≤ t) (htL : t < L) {fin : List (Proc H Msg)}
    (hs : Steps (network G M L) fin) (hT : Terminal fin) :
    ∃ c', Steps (network G M L) c' ∧ Steps c' fin ∧
      (∀ z : Chan, z.internal = true →
        (z ∈ c'.flatMap Proc.outs ↔ z ∈ netOuts G L ∧ 4 * t + 3 ≤ z.tk)) ∧
      (∀ v, v < G.n →
        Proc.inp (Chan.g t v) (fun _ => vert G M (L - t) (t + 1) v (hid G M t v)) ∈ c') := by
  obtain ⟨c', s1, s2, hpend, _⟩ := network_boundary G M L hG hL ht htL hs hT
  refine ⟨c', s1, s2, hpend, ?_⟩
  have hP := prog_steps s1 (network_prog G M L hG hL)
  have hV := vok_steps G M L hG.pos s1 (network_snd G M L) (network_vok G M L hG hL)
  intro v hv
  have hg : Chan.g t v ∈ c'.flatMap Proc.outs :=
    (hpend _ rfl).2 ⟨(mem_netOuts_g G L t v).2 ⟨ht, htL, hv⟩, by rw [tk_g]; omega⟩
  obtain ⟨Y, hYc, hY⟩ := List.mem_flatMap.1 ((hP.2.2.1 _ rfl).1 hg)
  have hYs := (hP.2.1 Y hYc).2.2
  have hYseq := ins_seq Y _ hY rfl
  -- the head channel of a component is pending, hence has key at least `4t+3`
  have pendO : ∀ ch : Chan, ch.internal = true → ch ∈ Y.outs → 4 * t + 3 ≤ ch.tk :=
    fun ch hi h => ((hpend ch hi).1 (List.mem_flatMap.2 ⟨Y, hYc, h⟩)).2
  have pendI : ∀ ch : Chan, ch.internal = true → ch ∈ Y.ins → 4 * t + 3 ≤ ch.tk :=
    fun ch hi h => ((hpend ch hi).1 ((hP.2.2.1 ch hi).2 (List.mem_flatMap.2 ⟨Y, hYc, h⟩))).2
  rcases hV Y hYc with (⟨r, t', j, rfl, _⟩ | ⟨t', w, rfl, _⟩ | ⟨t', u, w, rfl⟩ |
    ⟨t', u, w, y, rfl⟩) | ⟨w, hF⟩
  · rw [CF_ins, List.mem_append] at hY
    rcases hY with hY | hY
    · obtain ⟨i, _, e⟩ := List.mem_map.1 hY; cases e
    · obtain ⟨s, x, _, e⟩ := ctrlIns_shape G _ _ _ hY; cases e
  · simp [Proc.ins] at hY
  · simp [relay, Proc.ins] at hY
  · simp [Proc.ins] at hY
  · cases hF with
    | send k s pre u us hk hpre =>
      have h1 := pendO (Chan.c (s + 1) w u) rfl (by simp [Proc.outs])
      rcases head_bound hYs rfl hv hYseq with e | ⟨_, h2⟩
      · cases e
      · rw [tk_c] at h1 h2; omega
    | recv k s pre u us hk hpre =>
      have h1 := pendI (Chan.d (s + 1) u w) rfl (by simp [Proc.ins])
      rcases head_bound hYs rfl hv hYseq with e | ⟨_, h2⟩
      · cases e
      · rw [tk_d] at h1 h2; omega
    | ackLast s hs' =>
      have h1 := pendO (Chan.q (s + 1) w) rfl (by simp [Proc.outs])
      rcases head_bound hYs rfl hv hYseq with e | ⟨_, h2⟩
      · cases e
      · rw [tk_q] at h1 h2; omega
    | ack k s hk hk0 =>
      have h1 := pendO (Chan.q (s + 1) w) rfl (by simp [Proc.outs])
      rcases head_bound hYs rfl hv hYseq with e | ⟨_, h2⟩
      · cases e
      · rw [tk_q] at h1 h2; omega
    | wait k s hk hk0 =>
      have h1 := pendI (Chan.g (s + 1) w) rfl (by simp [Proc.ins])
      rw [tk_g] at h1
      rcases head_bound hYs rfl hv hYseq with e | ⟨hr, h2⟩
      · injection e with e1 e2
        subst e1; subst e2
        have hk' : L - (s + 1) = k := by omega
        rw [hk']
        exact hYc
      · rw [tk_g] at h2
        rw [vert_seq] at hr
        have := vertSeq_tk G w k (s + 2) _ hr
        rw [tk_g] at this
        omega
    | fin => simp [Proc.ins] at hY

end Mpnn
