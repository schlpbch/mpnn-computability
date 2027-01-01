import Mpnn.Value
/-!
# Intermediate round boundaries (semantic form)

Part A: shapes of residual components (controller forms), ownership classes.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

/-! ### Plain processes: no `par`, no controller-owned channel -/

inductive Cls
  | V (v : Nat)
  | R (t u v : Nat)
  | Ct
  deriving DecidableEq

def ownOut : Chan → Cls
  | .c _ v _ => .V v
  | .d t u v => .R t u v
  | .q _ v   => .V v
  | .g _ _   => .Ct
  | .o v     => .V v

def ownIn : Chan → Cls
  | .c t v u => .R t v u
  | .d _ _ v => .V v
  | .q _ _   => .Ct
  | .g _ v   => .V v
  | .o v     => .V v

def Proc.Plain : (Proc H Msg) → Prop
  | .nil        => True
  | .out ch _ k => ownOut ch ≠ Cls.Ct ∧ k.Plain
  | .inp ch k   => ownIn ch ≠ Cls.Ct ∧ ∀ x, (k x).Plain
  | .par _ _    => False

theorem plain_sendAll (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) :
    ∀ (ns : List Nat) (K : (Proc H Msg)), K.Plain → (sendAll G M t v h ns K).Plain
  | [], K, hK => by simpa [sendAll] using hK
  | u :: us, K, hK => by
    simp only [sendAll, Proc.Plain]
    exact ⟨by simp [ownOut], plain_sendAll G M t v h us K hK⟩

theorem plain_recvAll (t v : Nat) :
    ∀ (ns : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)), (∀ a, (K a).Plain) → (recvAll t v ns acc K).Plain
  | [], acc, K, h => by simpa [recvAll] using h acc
  | u :: us, acc, K, h => by
    simp only [recvAll, Proc.Plain]
    exact ⟨by simp [ownIn], fun x => plain_recvAll t v us _ K h⟩

theorem plain_vert (G : Graph XV XE) (M : Model XV XE H Msg A) : ∀ k t v h, (vert G M k t v h).Plain
  | 0, t, v, h => by simp [vert, Proc.Plain]
  | k + 1, t, v, h => by
    simp only [vert]
    apply plain_sendAll
    apply plain_recvAll
    intro a
    by_cases hk : k = 0
    · simp [hk, Proc.Plain, ownOut]
    · simp [hk, Proc.Plain, ownOut, ownIn, plain_vert G M k (t + 1) v]

theorem plain_relay (t u v : Nat) : (relay (H := H) (Msg := Msg) t u v).Plain := by
  simp [relay, Proc.Plain, ownOut, ownIn]

theorem plain_out_cont {ch v} {p : Proc H Msg} (h : (Proc.out ch v p).Plain) : p.Plain := h.2
theorem plain_inp_cont {ch} {k : Val H Msg → Proc H Msg} (h : (Proc.inp ch k).Plain) (x) : (k x).Plain := h.2 x

theorem plain_flat : ∀ p : (Proc H Msg), p.Plain → ∀ x ∈ flat p, x = p ∧ x.Plain := by
  intro p; cases p with
  | nil => intro _ x hx; simp [flat] at hx
  | out ch v k => intro h x hx; simp [flat] at hx; subst hx; exact ⟨rfl, h⟩
  | inp ch k => intro h x hx; simp [flat] at hx; subst hx; exact ⟨rfl, h⟩
  | par a b => intro h; exact absurd h (by simp [Proc.Plain])

/-! ### Controller forms -/

def Kc (G : Graph XV XE) (r t : Nat) : (Proc H Msg) :=
  if r = 0 then .nil
  else parAll ((G.verts.map fun v => Proc.out (Chan.g t v) .unit .nil) ++ [ctrl (H := H) (Msg := Msg) G r (t + 1)])

def CF (G : Graph XV XE) (r t j : Nat) : (Proc H Msg) := ackAll t (G.verts.drop j) (Kc (H := H) (Msg := Msg) G r t)

theorem ctrl_succ (G : Graph XV XE) (r t : Nat) : ctrl (H := H) (Msg := Msg) G (r + 1) t = CF (H := H) (Msg := Msg) G r t 0 := by
  simp [ctrl, CF, Kc]

theorem verts_drop_cons (G : Graph XV XE) {j : Nat} (hj : j < G.n) :
    G.verts.drop j = j :: G.verts.drop (j + 1) := by
  unfold Graph.verts
  rw [List.drop_eq_getElem_cons (by simpa using hj)]
  simp

theorem verts_drop_n (G : Graph XV XE) : G.verts.drop G.n = [] := by
  simp [Graph.verts]

theorem CF_inp (G : Graph XV XE) {r t j : Nat} (hj : j < G.n) :
    CF (H := H) (Msg := Msg) G r t j = Proc.inp (Chan.q t j) (fun _ => CF (H := H) (Msg := Msg) G r t (j + 1)) := by
  unfold CF; rw [verts_drop_cons G hj]; rfl

theorem CF_last (G : Graph XV XE) (r t : Nat) : CF (H := H) (Msg := Msg) G r t G.n = Kc (H := H) (Msg := Msg) G r t := by
  unfold CF; rw [verts_drop_n]; rfl

theorem flat_parAll : ∀ l : List (Proc H Msg), flat (parAll l) = l.flatMap flat
  | [] => by simp [parAll, flat]
  | p :: ps => by simp [parAll, flat, flat_parAll ps]

theorem flat_Kc (G : Graph XV XE) (hn : 0 < G.n) {L r t : Nat} (hrt : r + t = L) (ht : 1 ≤ t) :
    ∀ x ∈ flat (Kc (H := H) (Msg := Msg) G r t), (∃ r' t' j, x = CF (H := H) (Msg := Msg) G r' t' j ∧ r' + t' = L ∧ 1 ≤ t' ∧ j < G.n) ∨
      (∃ t' v, x = Proc.out (Chan.g t' v) .unit Proc.nil ∧ 1 ≤ t' ∧ t' < L ∧ v < G.n) := by
  intro x hx
  unfold Kc at hx
  by_cases hr : r = 0
  · simp [hr, flat] at hx
  · simp only [hr, ite_false, flat_parAll, List.flatMap_append, List.mem_append,
      List.mem_flatMap, List.mem_map] at hx
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rcases hx with ⟨y, ⟨v, hv, rfl⟩, hy⟩ | ⟨y, hy, hx⟩
    · simp [flat] at hy; subst hy
      right; exact ⟨t, v, rfl, ht, by omega, by simpa [Graph.verts] using hv⟩
    · simp at hy; subst hy
      rw [ctrl_succ, CF_inp G hn] at hx
      simp [flat] at hx; subst hx
      left; refine ⟨r', t + 1, 0, ?_, by omega, by omega, hn⟩
      rw [CF_inp G hn]

/-! ### Traces: the exact, value-independent channel sequence of a `par`-free process -/

def Proc.Tr : List Chan → (Proc H Msg) → Prop
  | l, .nil        => l = []
  | l, .out ch _ k => (ch.internal = true → ∃ l', l = ch :: l' ∧ Proc.Tr l' k) ∧
                      (ch.internal = false → Proc.Tr l k)
  | l, .inp ch k   => ∃ l', l = ch :: l' ∧ ∀ x, Proc.Tr l' (k x)
  | _, .par _ _    => False

theorem tr_seq : ∀ (p : (Proc H Msg)) (l : List Chan), p.Tr l → p.seq = l := by
  intro p; induction p with
  | nil => intro l h; simpa [Proc.Tr, Proc.seq] using h.symm
  | out ch v k ih =>
    intro l h
    simp only [Proc.Tr] at h
    simp only [Proc.seq]
    cases hc : ch.internal with
    | true => obtain ⟨l', rfl, h'⟩ := h.1 hc; simp [ih l' h']
    | false => simpa using ih l (h.2 hc)
  | inp ch k ih =>
    intro l h
    simp only [Proc.Tr] at h
    obtain ⟨l', rfl, h'⟩ := h
    simp [Proc.seq, ih .unit l' (h' .unit)]
  | par a b _ _ => intro l h; simp [Proc.Tr] at h

theorem tr_flat : ∀ (p : (Proc H Msg)) (l : List Chan), p.Tr l → ∀ x ∈ flat p, x = p := by
  intro p; cases p with
  | nil => intro _ _ x hx; simp [flat] at hx
  | out ch v k => intro _ _ x hx; simpa [flat] using hx
  | inp ch k => intro _ _ x hx; simpa [flat] using hx
  | par a b => intro l h; simp [Proc.Tr] at h

theorem tr_sendAll (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) (l : List Chan) :
    ∀ (ns : List Nat) (K : (Proc H Msg)), K.Tr l → (sendAll G M t v h ns K).Tr (ns.map (Chan.c t v) ++ l)
  | [], K, hK => by simpa [sendAll] using hK
  | u :: us, K, hK => by
    simp only [sendAll, Proc.Tr, Chan.internal, List.map_cons, List.cons_append]
    exact ⟨fun _ => ⟨_, rfl, tr_sendAll G M t v h l us K hK⟩, fun h => by cases h⟩

theorem tr_recvAll (t v : Nat) (l : List Chan) :
    ∀ (ns : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)), (∀ a, (K a).Tr l) →
      (recvAll t v ns acc K).Tr (ns.map (fun u => Chan.d t u v) ++ l)
  | [], acc, K, h => by simpa [recvAll] using h acc
  | u :: us, acc, K, h => by
    simp only [recvAll, Proc.Tr, List.map_cons, List.cons_append]
    exact ⟨_, rfl, fun x => tr_recvAll t v l us _ K h⟩

theorem tr_vert (G : Graph XV XE) (M : Model XV XE H Msg A) : ∀ k t v h, (vert G M k t v h).Tr (vertSeq G k t v)
  | 0, t, v, h => by simp [vert, vertSeq, Proc.Tr]
  | k + 1, t, v, h => by
    simp only [vert, vertSeq]
    apply tr_sendAll
    apply tr_recvAll
    intro a
    by_cases hk : k = 0
    · simp [hk, Proc.Tr, Chan.internal]
    · simp only [hk, ite_false, Proc.Tr, Chan.internal]
      exact ⟨fun _ => ⟨_, rfl, _, rfl, fun _ => tr_vert G M k (t + 1) v _⟩, fun h => by cases h⟩

/-! ### The shape invariant -/

/-- `p` is a residual of vertex `v`'s thread. -/
def IsV (G : Graph XV XE) (L v : Nat) (p : (Proc H Msg)) : Prop :=
  v < G.n ∧ p.Plain ∧ ∃ pre l, p.Tr l ∧ pre ++ l = vertSeq G L 1 v

def Shape (G : Graph XV XE) (L : Nat) (p : (Proc H Msg)) : Prop :=
  (∃ r t j, p = CF (H := H) (Msg := Msg) G r t j ∧ r + t = L ∧ 1 ≤ t ∧ j < G.n) ∨
  (∃ t v, p = Proc.out (Chan.g t v) .unit Proc.nil ∧ 1 ≤ t ∧ t < L ∧ v < G.n) ∨
  (∃ t u v, p = relay (H := H) (Msg := Msg) t u v) ∨
  (∃ t u v x, p = Proc.out (Chan.d t u v) x Proc.nil) ∨
  (∃ v, IsV G L v p)

def ShapeOK (G : Graph XV XE) (L : Nat) (cs : List (Proc H Msg)) : Prop := ∀ p ∈ cs, Shape G L p

theorem network_shape (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L) :
    ShapeOK G L (network G M L) := by
  intro p hp
  simp only [network, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with (⟨v, hv, rfl⟩ | ⟨i, _, e, _, rfl⟩) | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, by simpa [Graph.verts] using hv,
      plain_vert G M _ _ _ _, [], _, tr_vert G M _ _ _ _, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
  · obtain ⟨r, rfl⟩ : ∃ r, L = r + 1 := ⟨L - 1, by omega⟩
    rw [ctrl_succ]
    exact Or.inl ⟨r, 1, 0, rfl, by omega, Nat.le_refl _, hG.pos⟩

theorem shape_step (G : Graph XV XE) (L : Nat) (hn : 0 < G.n) {cs cs' : List (Proc H Msg)}
    (hs : ShapeOK G L cs) (st : Step cs cs') : ShapeOK G L cs' := by
  cases st with
  | comm ch v p k rest hc hc' =>
    have hmem : ∀ x, x ∈ cs' → x ∈ rest ∨ x ∈ flat p ∨ x ∈ flat (k v) := by
      intro x hx
      have := (hc'.mem_iff).1 hx
      simpa [or_assoc] using this
    have ho : Proc.out ch v p ∈ cs := hc.mem_iff.2 (by simp)
    have hi : Proc.inp ch k ∈ cs := hc.mem_iff.2 (by simp)
    intro x hx
    rcases hmem x hx with hr | hp | hk
    · exact hs x (hc.mem_iff.2 (by simp [hr]))
    · rcases hs _ ho with ⟨r, t, j, h, _, _, hj⟩ | ⟨t, w, h, _⟩ | ⟨t, u, w, h⟩ |
        ⟨t, u, w, y, h⟩ | ⟨w, hw, hpl, pre, l, htr, hpre⟩
      · rw [CF_inp G hj] at h; cases h
      · injection h with _ _ hp'; subst hp'; simp [flat] at hp
      · simp [relay] at h
      · injection h with _ _ hp'; subst hp'; simp [flat] at hp
      · simp only [Proc.Tr] at htr
        cases hc1 : ch.internal with
        | true =>
          obtain ⟨l', rfl, h'⟩ := htr.1 hc1
          have := tr_flat p l' h' x hp; subst this
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hw, hpl.2, pre ++ [ch], l', h', by simpa using hpre⟩)))
        | false =>
          have h' := htr.2 hc1
          have := tr_flat p l h' x hp; subst this
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hw, hpl.2, pre, l, h', hpre⟩)))
    · rcases hs _ hi with ⟨r, t, j, h, hrt, ht, hj⟩ | ⟨t, w, h, _⟩ | ⟨t, u, w, h⟩ |
        ⟨t, u, w, y, h⟩ | ⟨w, hw, hpl, pre, l, htr, hpre⟩
      · rw [CF_inp G hj] at h
        injection h with e1 e2; subst e2
        by_cases hj1 : j + 1 < G.n
        · rw [CF_inp G hj1] at hk
          simp [flat] at hk; subst hk
          exact Or.inl ⟨r, t, j + 1, (CF_inp G hj1).symm, hrt, ht, hj1⟩
        · have : j + 1 = G.n := by omega
          rw [this, CF_last] at hk
          exact flat_Kc G hn hrt ht x hk |>.elim
            (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
      · cases h
      · simp only [relay] at h
        injection h with e1 e2; subst e2
        simp [flat] at hk; subst hk
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, u, w, v, rfl⟩)))
      · cases h
      · simp only [Proc.Tr] at htr
        obtain ⟨l', rfl, h'⟩ := htr
        have := tr_flat _ l' (h' v) x hk; subst this
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hw, hpl.2 v, pre ++ [ch], l', h' v, by simpa using hpre⟩)))

theorem shape_steps (G : Graph XV XE) (L : Nat) (hn : 0 < G.n) {cs cs' : List (Proc H Msg)}
    (st : Steps cs cs') (hs : ShapeOK G L cs) : ShapeOK G L cs' := by
  induction st with
  | refl => exact hs
  | head h _ ih => exact ih (shape_step G L hn hs h)

/-! ### Auxiliary facts -/

theorem seq_sub : ∀ (p : (Proc H Msg)) (z : Chan), z ∈ p.seq → z ∈ p.outs ∨ z ∈ p.ins := by
  intro p; induction p with
  | nil => intro z h; simp [Proc.seq] at h
  | out ch v k ih =>
    intro z h
    simp only [Proc.seq] at h
    simp only [Proc.outs, Proc.ins, List.mem_cons]
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl (Or.inl rfl)
      · rcases ih z h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    · rcases ih z h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | inp ch k ih =>
    intro z h
    simp only [Proc.seq, List.mem_cons] at h
    simp only [Proc.outs, Proc.ins, List.mem_cons]
    rcases h with rfl | h
    · exact Or.inr (Or.inl rfl)
    · rcases ih .unit z h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | par a b iha ihb =>
    intro z h
    simp only [Proc.seq, List.mem_append] at h
    simp only [Proc.outs, Proc.ins, List.mem_append]
    rcases h with h | h
    · rcases iha z h with h | h <;> simp [h]
    · rcases ihb z h with h | h <;> simp [h]

theorem plain_ins : ∀ (p : (Proc H Msg)), p.Plain → ∀ z ∈ p.ins, ownIn z ≠ Cls.Ct := by
  intro p; induction p with
  | nil => intro _ z h; simp [Proc.ins] at h
  | out ch v k ih => intro hp z h; exact ih hp.2 z (by simpa [Proc.ins] using h)
  | inp ch k ih =>
    intro hp z h
    simp only [Proc.ins, List.mem_cons] at h
    rcases h with rfl | h
    · exact hp.1
    · exact ih .unit (hp.2 .unit) z h
  | par a b _ _ => intro hp; simp [Proc.Plain] at hp

theorem mem_verts_drop (G : Graph XV XE) (i j : Nat) : i ∈ G.verts.drop j ↔ j ≤ i ∧ i < G.n := by
  constructor
  · intro h
    obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.1 h
    simp [Graph.verts] at hm e
    omega
  · rintro ⟨h1, h2⟩
    exact List.mem_iff_getElem.2 ⟨i - j, by simp [Graph.verts]; omega, by simp [Graph.verts]; omega⟩

theorem Kc_outs (G : Graph XV XE) (r t : Nat) : (Kc (H := H) (Msg := Msg) G r t).outs = ctrlOuts G (r + 1) t := by
  unfold Kc; by_cases hr : r = 0
  · simp [hr, ctrlOuts, Proc.outs]
  · simp [hr, ctrlOuts, parAll_outs, List.flatMap_append, List.flatMap_map, Proc.outs, ctrl_outs,
      flatMap_singleton']

theorem Kc_ins (G : Graph XV XE) (r t : Nat) : (Kc (H := H) (Msg := Msg) G r t).ins = ctrlIns G r (t + 1) := by
  unfold Kc; by_cases hr : r = 0
  · simp [hr, ctrlIns, Proc.ins]
  · simp [hr, parAll_ins, List.flatMap_append, List.flatMap_map, Proc.ins, ctrl_ins]

theorem CF_outs (G : Graph XV XE) (r t j : Nat) : (CF (H := H) (Msg := Msg) G r t j).outs = ctrlOuts G (r + 1) t := by
  unfold CF; rw [ackAll_outs, Kc_outs]

theorem CF_ins (G : Graph XV XE) (r t j : Nat) :
    (CF (H := H) (Msg := Msg) G r t j).ins = (G.verts.drop j).map (Chan.q t) ++ ctrlIns G r (t + 1) := by
  unfold CF; rw [ackAll_ins, Kc_ins]

theorem CF_has_last (G : Graph XV XE) {L r t j : Nat} (hrt : r + t = L) (hj : j < G.n) :
    Chan.q L (G.n - 1) ∈ (CF (H := H) (Msg := Msg) G r t j).ins := by
  rw [CF_ins, List.mem_append]
  by_cases hr : r = 0
  · left
    have : t = L := by omega
    subst this
    exact List.mem_map.2 ⟨G.n - 1, (mem_verts_drop G _ _).2 ⟨by omega, by omega⟩, rfl⟩
  · right
    exact (mem_ctrlIns G r (t + 1) _).2 ⟨L, G.n - 1, by omega, by omega, by omega, rfl⟩

theorem mem_vertSeq_sub (G : Graph XV XE) (M : Model XV XE H Msg A) (k t v : Nat) (b : Chan)
    (h : b ∈ vertSeq G k t v) : b ∈ vertOuts G k t v ∨ b ∈ vertIns G k t v := by
  rw [← vert_seq G M k t v (M.ι (G.vattr 0))] at h
  rw [← vert_outs G M k t v (M.ι (G.vattr 0)), ← vert_ins G M k t v (M.ι (G.vattr 0))]
  exact seq_sub _ _ h

theorem vertSeq_of_outs (G : Graph XV XE) (M : Model XV XE H Msg A) (k t v : Nat) (b : Chan)
    (h : b ∈ vertOuts G k t v) (hb : b.internal = true) : b ∈ vertSeq G k t v := by
  rw [← vert_seq G M k t v (M.ι (G.vattr 0))]; rw [← vert_outs G M k t v (M.ι (G.vattr 0))] at h
  exact outs_seq _ _ h hb

theorem vertSeq_of_ins (G : Graph XV XE) (M : Model XV XE H Msg A) (k t v : Nat) (b : Chan)
    (h : b ∈ vertIns G k t v) (hb : b.internal = true) : b ∈ vertSeq G k t v := by
  rw [← vert_seq G M k t v (M.ι (G.vattr 0))]; rw [← vert_ins G M k t v (M.ι (G.vattr 0))] at h
  exact ins_seq _ _ h hb

/-- Members of vertex `v`'s static thread: kind, owner and tie bound. -/
theorem vs_cases (G : Graph XV XE) (M : Model XV XE H Msg A) (hG : G.Wf) (k t v : Nat) (hv : v < G.n) (b : Chan)
    (h : b ∈ vertSeq G k t v) (hb : b.internal = true) :
    b.tie G < G.n ∧ ((∃ s u, b = Chan.c s v u) ∨ (∃ s, b = Chan.q s v) ∨
      (∃ s u, b = Chan.d s u v) ∨ (∃ s, b = Chan.g s v)) := by
  rcases mem_vertSeq_sub G M k t v b h with h | h
  · rcases (mem_vertOuts G v k t b).1 h with ⟨s, u, _, _, hu, rfl⟩ | ⟨s, _, _, rfl⟩ | ⟨rfl, _⟩
    · exact ⟨tie_lt hG hu, Or.inl ⟨s, u, rfl⟩⟩
    · exact ⟨hv, Or.inr (Or.inl ⟨s, rfl⟩)⟩
    · simp [Chan.internal] at hb
  · rcases (mem_vertIns G v k t b).1 h with ⟨s, u, _, _, hu, rfl⟩ | ⟨s, _, _, rfl⟩
    · exact ⟨tie_lt hG hu, Or.inr (Or.inr (Or.inl ⟨s, u, rfl⟩))⟩
    · exact ⟨hv, Or.inr (Or.inr (Or.inr ⟨s, rfl⟩))⟩

theorem flatMap_unique {α β : Type} (f : α → List β) :
    ∀ l : List α, (l.flatMap f).Nodup → ∀ x ∈ l, ∀ y ∈ l, ∀ z, z ∈ f x → z ∈ f y → x = y
  | [], _, x, hx, _, _, _, _, _ => by cases hx
  | a :: as, h, x, hx, y, hy, z, zx, zy => by
    simp only [List.flatMap_cons] at h
    rw [List.nodup_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · rw [ex, ey]
    · subst ex; exact absurd rfl (h3 z zx z (List.mem_flatMap.2 ⟨y, hy', zy⟩))
    · subst ey; exact absurd rfl (h3 z zy z (List.mem_flatMap.2 ⟨x, hx', zx⟩))
    · exact flatMap_unique f as h2 x hx' y hy' z zx zy

/-- A step with its channel made explicit. -/
theorem step_ch {cs cs' : List (Proc H Msg)} (hU : CfgUnif cs) {ch : Chan} {v : Val H Msg} {p : (Proc H Msg)}
    {k : Val H Msg → (Proc H Msg)} {rest : List (Proc H Msg)}
    (h1 : List.Perm cs (Proc.out ch v p :: Proc.inp ch k :: rest))
    (h2 : List.Perm cs' (rest ++ flat p ++ flat (k v))) :
    (cs.flatMap Proc.outs).Perm (ch :: cs'.flatMap Proc.outs) ∧
    (cs.flatMap Proc.ins).Perm (ch :: cs'.flatMap Proc.ins) := by
  have hU1 : ∀ q ∈ (Proc.out ch v p :: Proc.inp ch k :: rest), q.Unif :=
    fun q hq => hU q (h1.mem_iff.mpr hq)
  obtain ⟨hk1, hk2, hk3⟩ : (∀ x, (k x).Unif) ∧ (∀ x, (k x).outs = (k .unit).outs) ∧
      (∀ x, (k x).ins = (k .unit).ins) := by
    simpa [Proc.Unif] using hU1 (Proc.inp ch k) (by simp)
  have key : ∀ P K R : List Chan, (P ++ (K ++ R)).Perm (R ++ P ++ K) := by
    intro P K R
    rw [List.perm_iff_count]; intro a
    simp [List.count_append]; omega
  refine ⟨?_, ?_⟩
  · have e1 := h1.flatMap_right Proc.outs
    have e2 := h2.flatMap_right Proc.outs
    simp only [List.flatMap_cons, List.flatMap_append, flat_outs, Proc.outs, hk2 v] at e1 e2
    refine e1.trans ?_
    refine List.Perm.trans ?_ (List.Perm.cons ch e2.symm)
    exact List.Perm.cons ch (by simpa using key _ _ _)
  · have e1 := h1.flatMap_right Proc.ins
    have e2 := h2.flatMap_right Proc.ins
    simp only [List.flatMap_cons, List.flatMap_append, flat_ins, Proc.ins, hk3 v] at e1 e2
    refine e1.trans ?_
    refine List.Perm.trans List.perm_middle ?_
    refine List.Perm.trans ?_ (List.Perm.cons ch e2.symm)
    exact List.Perm.cons ch (by simpa using key _ _ _)

theorem steps_snoc {a b c : List (Proc H Msg)} (h : Steps a b) (st : Step b c) : Steps a c := by
  induction h with
  | refl => exact Steps.head st (Steps.refl _)
  | head s _ ih => exact Steps.head s (ih st)

theorem steps_split {a b : List (Proc H Msg)} (hs : Steps a b) (z : Chan)
    (h1 : z ∈ a.flatMap Proc.ins) (h2 : z ∉ b.flatMap Proc.ins) :
    ∃ c c', Steps a c ∧ Step c c' ∧ Steps c' b ∧
      z ∈ c.flatMap Proc.ins ∧ z ∉ c'.flatMap Proc.ins := by
  induction hs with
  | refl => exact absurd h1 h2
  | head st rest ih =>
    rename_i a0 b0 c0
    by_cases hz : z ∈ b0.flatMap Proc.ins
    · obtain ⟨c, c', s1, s, s2, hc, hc'⟩ := ih hz h2
      exact ⟨c, c', Steps.head st s1, s, s2, hc, hc'⟩
    · exact ⟨_, _, Steps.refl _, st, rest, h1, hz⟩

/-! ### Locating the thread that owns a pending channel -/

theorem locate_out (G : Graph XV XE) (L : Nat) {Y : (Proc H Msg)} {z : Chan} (hY : Shape G L Y)
    (hz : z ∈ Y.outs) (h1 : ∀ s v, z ≠ Chan.g s v) (h2 : ∀ s u v, z ≠ Chan.d s u v) :
    ∃ w, IsV G L w Y := by
  rcases hY with ⟨r, t, j, rfl, _⟩ | ⟨t, v, rfl, _⟩ | ⟨t, u, v, rfl⟩ | ⟨t, u, v, x, rfl⟩ | h
  · rw [CF_outs] at hz
    obtain ⟨s, v, _, rfl⟩ := ctrlOuts_shape G _ _ _ hz
    exact absurd rfl (h1 s v)
  · simp [Proc.outs] at hz; exact absurd hz (h1 _ _)
  · simp [relay, Proc.outs] at hz; exact absurd hz (h2 _ _ _)
  · simp [Proc.outs] at hz; exact absurd hz (h2 _ _ _)
  · exact h

theorem locate_in (G : Graph XV XE) (L : Nat) {Y : (Proc H Msg)} {z : Chan} (hY : Shape G L Y)
    (hz : z ∈ Y.ins) (h1 : ∀ s v, z ≠ Chan.q s v) (h2 : ∀ s u v, z ≠ Chan.c s u v) :
    ∃ w, IsV G L w Y := by
  rcases hY with ⟨r, t, j, rfl, _⟩ | ⟨t, v, rfl, _⟩ | ⟨t, u, v, rfl⟩ | ⟨t, u, v, x, rfl⟩ | h
  · rw [CF_ins, List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hz
      exact absurd rfl (h1 _ _)
    · obtain ⟨s, v, _, rfl⟩ := ctrlIns_shape G _ _ _ hz
      exact absurd rfl (h1 s v)
  · simp [Proc.ins] at hz
  · simp [relay, Proc.ins] at hz; exact absurd hz (h2 _ _ _)
  · simp [Proc.ins] at hz
  · exact h

/-! ### The configuration just before the last acknowledgement of round `t` -/

structure AtAck (G : Graph XV XE) (L t r : Nat) (c : List (Proc H Msg)) : Prop where
  hG   : G.WfNonempty
  hrt  : r + t = L
  ht   : 1 ≤ t
  hr   : 1 ≤ r
  hP   : Prog G G.n c
  hS   : ShapeOK G L c
  hsub : ∀ z ∈ c.flatMap Proc.outs, z ∈ netOuts G L
  hO   : ∃ val p, Proc.out (Chan.q t (G.n - 1)) val p ∈ c
  hX   : CF (H := H) (Msg := Msg) G r t (G.n - 1) ∈ c

/-- All earlier acknowledgements of round `t` have been consumed. -/
theorem AtAck.acks_done {G : Graph XV XE} {L t r : Nat} {c : List (Proc H Msg)} (h : AtAck G L t r c)
    (j : Nat) (hj : j < G.n - 1) : Chan.q t j ∉ c.flatMap Proc.outs := by
  intro hq
  have hq' := (h.hP.2.2.1 _ rfl).1 hq
  obtain ⟨Y, hYc, hY⟩ := List.mem_flatMap.1 hq'
  have hn := h.hG.pos
  rcases h.hS Y hYc with ⟨r', t', j', rfl, hrt', _, hj'⟩ | ⟨t', v, rfl, _⟩ | ⟨t', u, v, rfl⟩ |
    ⟨t', u, v, x, rfl⟩ | ⟨w, _, hpl, _⟩
  · have e : CF (H := H) (Msg := Msg) G r' t' j' = CF (H := H) (Msg := Msg) G r t (G.n - 1) :=
      flatMap_unique Proc.ins c h.hP.1.2.2 _ hYc _ h.hX _ (CF_has_last G hrt' hj')
        (CF_has_last G h.hrt (by omega))
    rw [e, CF_ins, List.mem_append] at hY
    rcases hY with hY | hY
    · obtain ⟨i, hi, e⟩ := List.mem_map.1 hY
      have := (mem_verts_drop G _ _).1 hi
      injection e with _ e2; omega
    · obtain ⟨s, v, hs, _, _, e⟩ := (mem_ctrlIns G _ _ _).1 hY
      injection e with e1 _; omega
  · simp [Proc.ins] at hY
  · simp [relay, Proc.ins] at hY
  · simp [Proc.ins] at hY
  · exact plain_ins Y hpl _ hY rfl

/-- Downward closure: no vertex thread still holds a channel below the round-`t` acks. -/
theorem AtAck.lower {G : Graph XV XE} {L t r : Nat} {c : List (Proc H Msg)} (h : AtAck G L t r c) (M : Model XV XE H Msg A)
    {Y : (Proc H Msg)} (hYc : Y ∈ c) {w : Nat} (hV : IsV G L w Y) {z : Chan} (hzY : z ∈ Y.seq)
    (hzi : z.internal = true) (hzt : z.tk < 4 * t + 2) : False := by
  obtain ⟨hw, hpl, pre, l, htr, hpre⟩ := hV
  have hseq := tr_seq Y l htr
  rw [hseq] at hzY
  have hG := h.hG
  have hzS : z ∈ vertSeq G L 1 w := by rw [← hpre]; exact List.mem_append_right _ hzY
  have htie := (vs_cases G M hG.toWf L 1 w hw z hzS hzi).1
  have hzq : RL G G.n z (Chan.q t w) := rl_of_tk (by rw [tk_q]; exact hzt) htie
  have hqS : Chan.q t w ∈ vertSeq G L 1 w :=
    vertSeq_of_outs G M L 1 w _ ((mem_vertOuts G w L 1 _).2
      (Or.inr (Or.inl ⟨t, h.ht, by have := h.hrt; omega, rfl⟩))) rfl
  have hpw : (pre ++ l).Pairwise (RL G G.n) := by
    rw [hpre]; exact vertSeq_pw G w G.n hw (hG.nodup w) (nbrs_length_le hG.toWf w) L 1
  rw [List.pairwise_append] at hpw
  obtain ⟨_, hl, hcross⟩ := hpw
  rw [← hpre, List.mem_append] at hqS
  rcases hqS with hq | hq
  · exact Nat.lt_asymm hzq (hcross _ hq _ hzY)
  · rw [← hseq] at hq
    rcases seq_sub Y _ hq with hq | hq
    · by_cases hwn : w < G.n - 1
      · exact h.acks_done w hwn (List.mem_flatMap.2 ⟨Y, hYc, hq⟩)
      · have hwe : w = G.n - 1 := by omega
        rw [hwe] at hq hzq
        obtain ⟨val, p, hO⟩ := h.hO
        have e : Y = Proc.out (Chan.q t (G.n - 1)) val p :=
          flatMap_unique Proc.outs c h.hP.1.2.1 _ hYc _ hO _ hq (by simp [Proc.outs])
        rw [e] at hseq
        simp [Proc.seq, Chan.internal] at hseq
        rw [← hseq] at hl hzY
        rw [List.pairwise_cons] at hl
        rcases List.mem_cons.1 hzY with e | hz
        · rw [e, tk_q] at hzt; omega
        · exact Nat.lt_asymm hzq (hl.1 _ hz)
    · exact plain_ins Y hpl _ hq rfl

/-- Upward closure: everything after the release `g t w` in vertex `w`'s thread is pending. -/
theorem AtAck.upper {G : Graph XV XE} {L t r : Nat} {c : List (Proc H Msg)} (h : AtAck G L t r c) (M : Model XV XE H Msg A)
    {w : Nat} (hw : w < G.n) {z : Chan} (hzS : z ∈ vertSeq G L 1 w) (hzi : z.internal = true)
    (hzt : 4 * t + 3 < z.tk) : z ∈ c.flatMap Proc.outs := by
  have hG := h.hG
  have hgX : Chan.g t w ∈ (CF (H := H) (Msg := Msg) G r t (G.n - 1)).outs := by
    rw [CF_outs]
    exact (mem_ctrlOuts G _ _ _).2 ⟨t, w, Nat.le_refl _, by have := h.hr; omega, hw, rfl⟩
  have hgo : Chan.g t w ∈ c.flatMap Proc.outs := List.mem_flatMap.2 ⟨_, h.hX, hgX⟩
  have hgi := (h.hP.2.2.1 _ rfl).1 hgo
  obtain ⟨Y, hYc, hY⟩ := List.mem_flatMap.1 hgi
  obtain ⟨w', hw', hpl, pre, l, htr, hpre⟩ :=
    locate_in G L (h.hS Y hYc) hY (by intro _ _ e; cases e) (by intro _ _ _ e; cases e)
  have hseq := tr_seq Y l htr
  have hgl : Chan.g t w ∈ l := by rw [← hseq]; exact ins_seq Y _ hY rfl
  have hgS : Chan.g t w ∈ vertSeq G L 1 w' := by rw [← hpre]; exact List.mem_append_right _ hgl
  have hww : w' = w := by
    rcases (vs_cases G M hG.toWf L 1 w' hw' _ hgS rfl).2 with
      ⟨s, u, e⟩ | ⟨s, e⟩ | ⟨s, u, e⟩ | ⟨s, e⟩
    · cases e
    · cases e
    · cases e
    · injection e with _ e2; exact e2.symm
  rw [hww] at hpre
  have hgz : RL G G.n (Chan.g t w) z := rl_of_tk (by rw [tk_g]; exact hzt) hw
  have hpw : (pre ++ l).Pairwise (RL G G.n) := by
    rw [hpre]; exact vertSeq_pw G w G.n hw (hG.nodup w) (nbrs_length_le hG.toWf w) L 1
  rw [List.pairwise_append] at hpw
  obtain ⟨_, _, hcross⟩ := hpw
  rw [← hpre, List.mem_append] at hzS
  rcases hzS with hz | hz
  · exact absurd (hcross _ hz _ hgl) (Nat.lt_asymm hgz)
  · rw [← hseq] at hz
    rcases seq_sub Y _ hz with hz | hz
    · exact List.mem_flatMap.2 ⟨Y, hYc, hz⟩
    · exact (h.hP.2.2.1 _ hzi).2 (List.mem_flatMap.2 ⟨Y, hYc, hz⟩)

/-- Exact pending set just before the last acknowledgement of round `t`. -/
theorem AtAck.pending {G : Graph XV XE} {L t r : Nat} {c : List (Proc H Msg)} (h : AtAck G L t r c) (M : Model XV XE H Msg A)
    (z : Chan) (hzi : z.internal = true) :
    z ∈ c.flatMap Proc.outs ↔
      z ∈ netOuts G L ∧ (z = Chan.q t (G.n - 1) ∨ 4 * t + 3 ≤ z.tk) := by
  have hG := h.hG
  have hn := hG.pos
  have mat := h.hP.2.2.1
  constructor
  · intro hz
    refine ⟨h.hsub z hz, ?_⟩
    apply Classical.byContradiction
    intro hneg
    have hne : z ≠ Chan.q t (G.n - 1) := fun e => hneg (Or.inl e)
    have htk : z.tk < 4 * t + 3 := by
      apply Classical.byContradiction; intro h'; exact hneg (Or.inr (by omega))
    have viaOut : (∀ s v, z ≠ Chan.g s v) → (∀ s u v, z ≠ Chan.d s u v) →
        ∃ Y, Y ∈ c ∧ z ∈ Y.seq ∧ ∃ w, IsV G L w Y := by
      intro h1 h2
      obtain ⟨Y, hYc, hY⟩ := List.mem_flatMap.1 hz
      exact ⟨Y, hYc, outs_seq Y z hY hzi, locate_out G L (h.hS Y hYc) hY h1 h2⟩
    have viaIn : (∀ s v, z ≠ Chan.q s v) → (∀ s u v, z ≠ Chan.c s u v) →
        ∃ Y, Y ∈ c ∧ z ∈ Y.seq ∧ ∃ w, IsV G L w Y := by
      intro h1 h2
      obtain ⟨Y, hYc, hY⟩ := List.mem_flatMap.1 ((mat z hzi).1 hz)
      exact ⟨Y, hYc, ins_seq Y z hY hzi, locate_in G L (h.hS Y hYc) hY h1 h2⟩
    cases z with
    | c s u w =>
      obtain ⟨Y, hYc, hzY, w', hV⟩ :=
        viaOut (by intro _ _ e; cases e) (by intro _ _ _ e; cases e)
      rw [tk_c] at htk
      exact h.lower M hYc hV hzY hzi (by rw [tk_c]; omega)
    | d s u w =>
      obtain ⟨Y, hYc, hzY, w', hV⟩ :=
        viaIn (by intro _ _ e; cases e) (by intro _ _ _ e; cases e)
      rw [tk_d] at htk
      exact h.lower M hYc hV hzY hzi (by rw [tk_d]; omega)
    | q s w =>
      obtain ⟨Y, hYc, hzY, w', hV⟩ :=
        viaOut (by intro _ _ e; cases e) (by intro _ _ _ e; cases e)
      rw [tk_q] at htk
      by_cases hst : s < t
      · exact h.lower M hYc hV hzY hzi (by rw [tk_q]; omega)
      · have hs : s = t := by omega
        obtain ⟨hw', hpl, pre, l, htr, hpre⟩ := hV
        have hzS : Chan.q s w ∈ vertSeq G L 1 w' := by
          rw [← hpre]; exact List.mem_append_right _ (by rw [← tr_seq Y l htr]; exact hzY)
        have hww : w = w' := by
          rcases (vs_cases G M hG.toWf L 1 w' hw' _ hzS rfl).2 with
            ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩
          · cases e
          · injection e
          · cases e
          · cases e
        have hlt : w < G.n - 1 := by
          have : w ≠ G.n - 1 := fun e => hne (by rw [e, hs])
          omega
        exact h.acks_done w hlt (by rw [← hs]; exact hz)
    | g s w =>
      obtain ⟨Y, hYc, hzY, w', hV⟩ :=
        viaIn (by intro _ _ e; cases e) (by intro _ _ _ e; cases e)
      rw [tk_g] at htk
      exact h.lower M hYc hV hzY hzi (by rw [tk_g]; omega)
    | o w => simp [Chan.internal] at hzi
  · rintro ⟨hnet, hor⟩
    rcases hor with rfl | htk
    · obtain ⟨val, p, hO⟩ := h.hO
      exact List.mem_flatMap.2 ⟨_, hO, by simp [Proc.outs]⟩
    · cases z with
      | c s u w =>
        rw [tk_c] at htk
        obtain ⟨h1, h2, hu, hw⟩ := (mem_netOuts_c G L s u w).1 hnet
        exact h.upper M hu (vertSeq_of_outs G M L 1 u _ ((mem_vertOuts G u L 1 _).2
          (Or.inl ⟨s, w, by omega, by omega, hw, rfl⟩)) rfl) rfl (by rw [tk_c]; omega)
      | d s u w =>
        rw [tk_d] at htk
        obtain ⟨h1, h2, hu, hw⟩ := (mem_netOuts_d G L s u w).1 hnet
        exact h.upper M (hG.bound u w hw).2 (vertSeq_of_ins G M L 1 w _ ((mem_vertIns G w L 1 _).2
          (Or.inl ⟨s, u, by omega, by omega, hG.symm u w hw, rfl⟩)) rfl) rfl (by rw [tk_d]; omega)
      | q s w =>
        rw [tk_q] at htk
        obtain ⟨_, hsL, hw⟩ := (mem_netOuts_q G L s w).1 hnet
        refine (mat _ rfl).2 (List.mem_flatMap.2 ⟨_, h.hX, ?_⟩)
        rw [CF_ins]
        exact List.mem_append_right _ ((mem_ctrlIns G _ _ _).2
          ⟨s, w, by omega, by have := h.hrt; omega, hw, rfl⟩)
      | g s w =>
        rw [tk_g] at htk
        obtain ⟨_, hsL, hw⟩ := (mem_netOuts_g G L s w).1 hnet
        refine List.mem_flatMap.2 ⟨_, h.hX, ?_⟩
        rw [CF_outs]
        exact (mem_ctrlOuts G _ _ _).2 ⟨s, w, by omega, by have := h.hrt; omega, hw, rfl⟩
      | o w => simp [Chan.internal] at hzi

/-! ### Main theorem: every complete run passes through round boundary `t` -/

/-- For `1 ≤ t < L`, every run to a terminal configuration passes through a configuration `c'`
whose pending internal channels are exactly the releases `g t v` and all channels of rounds
`> t`, and in which every component only ever emits the values prescribed by the MPNN. -/
theorem network_boundary (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.WfNonempty) (hL : 1 ≤ L)
    {t : Nat} (ht : 1 ≤ t) (htL : t < L) {fin : List (Proc H Msg)}
    (hs : Steps (network G M L) fin) (hT : Terminal fin) :
    ∃ c', Steps (network G M L) c' ∧ Steps c' fin ∧
      (∀ z : Chan, z.internal = true →
        (z ∈ c'.flatMap Proc.outs ↔ z ∈ netOuts G L ∧ 4 * t + 3 ≤ z.tk)) ∧
      (∀ p ∈ c', p.Snd (valOf G M L)) := by
  have hn := hG.pos
  have hfin := (network_deadlock_free G M L hG hL hs hT).2.1
  have h0 : Chan.q t (G.n - 1) ∈ (network G M L).flatMap Proc.ins := by
    rw [network_ins]; exact (mem_netIns_q G L t _).2 ⟨ht, by omega, by omega⟩
  obtain ⟨c, c', s1, st, s2, hin, hnot⟩ := steps_split hs _ h0 (by rw [hfin]; simp)
  have hP0 := network_prog G M L hG hL
  have hPc := prog_steps s1 hP0
  have hSc := shape_steps G L hn s1 (network_shape G M L hG hL)
  have hsnd := snd_steps (valOf G M L) (steps_snoc s1 st) (network_snd G M L)
  refine ⟨c', steps_snoc s1 st, s2, ?_, hsnd⟩
  cases st with
  | comm ch v p k rest h1 h2 =>
    obtain ⟨po, pi⟩ := step_ch hPc.1.1 h1 h2
    have hch : ch = Chan.q t (G.n - 1) := by
      rcases List.mem_cons.1 (pi.mem_iff.1 hin) with e | e
      · exact e.symm
      · exact absurd e hnot
    subst hch
    have hO : Proc.out (Chan.q t (G.n - 1)) v p ∈ c := h1.mem_iff.2 (by simp)
    have hI : Proc.inp (Chan.q t (G.n - 1)) k ∈ c := h1.mem_iff.2 (by simp)
    have hX : ∃ r, r + t = L ∧ CF (H := H) (Msg := Msg) G r t (G.n - 1) ∈ c := by
      rcases hSc _ hI with ⟨r', t', j', e, hrt', _, hj'⟩ | ⟨t', w, e, _⟩ | ⟨t', u, w, e⟩ |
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
    have hsub : ∀ z ∈ c.flatMap Proc.outs, z ∈ netOuts G L := by
      intro z hz
      have := steps_outs_sub s1 hP0 z hz
      rwa [network_outs] at this
    have hA : AtAck G L t r c := ⟨hG, hrt, ht, by omega, hPc, hSc, hsub, ⟨v, p, hO⟩, hX⟩
    have hnd : (Chan.q t (G.n - 1) :: c'.flatMap Proc.outs).Nodup := po.nodup_iff.1 hPc.1.2.1
    intro z hzi
    rw [List.nodup_cons] at hnd
    constructor
    · intro hz
      have hzc : z ∈ c.flatMap Proc.outs := po.mem_iff.2 (List.mem_cons_of_mem _ hz)
      obtain ⟨hnet, hor⟩ := (hA.pending M z hzi).1 hzc
      refine ⟨hnet, ?_⟩
      rcases hor with e | h
      · rw [e] at hz; exact absurd hz hnd.1
      · exact h
    · rintro ⟨hnet, htk⟩
      have hzc := (hA.pending M z hzi).2 ⟨hnet, Or.inr htk⟩
      rcases List.mem_cons.1 (po.mem_iff.1 hzc) with e | h
      · rw [e, tk_q] at htk; omega
      · exact h

end Mpnn
