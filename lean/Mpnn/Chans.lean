import Mpnn.Step
/-!
# Channel-use invariant (message completeness, syntactic core)

`Proc.outs` / `Proc.ins` list the channels of all output / input prefixes of a term.
Input continuations are probed at the value `0`; for the generated network this is
faithful because channel names never depend on received data (no channel mobility),
which is made precise by the lemmas `vert_outs` / `vert_ins`: the channel lists are
independent of the state parameter `h` and of every received value.

Main results (for a simple graph, i.e. duplicate-free neighbour lists):
* `network_outs_nodup`: every channel occurs in at most one output prefix;
* `network_ins_nodup`:  every channel occurs in at most one input prefix.
-/
namespace Mpnn

variable {XV XE H Msg A : Type}

def Proc.outs : (Proc H Msg) → List Chan
  | .nil        => []
  | .out ch _ k => ch :: k.outs
  | .inp _ k    => (k .unit).outs
  | .par p q    => p.outs ++ q.outs

def Proc.ins : (Proc H Msg) → List Chan
  | .nil        => []
  | .out _ _ k  => k.ins
  | .inp ch k   => ch :: (k .unit).ins
  | .par p q    => p.ins ++ q.ins

/-! ### Generic list lemmas -/

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_inj f hf xs h.2⟩
    rintro ⟨a, ha, hax⟩
    exact h.1 (hf a x hax ▸ ha)

theorem nodup_flatMap' {α β : Type} (f : α → List β) :
    ∀ l : List α, l.Nodup → (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ c, c ∈ f x → c ∉ f y) → (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: xs, hl, h1, h2 => by
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨h1 x (by simp), nodup_flatMap' f xs hl.2 (fun y hy => h1 y (by simp [hy]))
      (fun a ha b hb hab => h2 a (by simp [ha]) b (by simp [hb]) hab), ?_⟩
    intro a ha b hb hab
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
    have hxy : x ≠ y := fun e => hl.1 (e ▸ hy)
    exact h2 x (by simp) y (by simp [hy]) hxy a ha (hab ▸ hby)

theorem flatMap_singleton' {α β : Type} (f : α → β) :
    ∀ l : List α, l.flatMap (fun a => [f a]) = l.map f
  | [] => rfl
  | x :: xs => by simp [flatMap_singleton' f xs]

theorem flatMap_flatMap' {α β γ : Type} (f : α → List β) (g : β → List γ) :
    ∀ l : List α, (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g)
  | [] => rfl
  | x :: xs => by simp [List.flatMap_append, flatMap_flatMap' f g xs]

/-! ### Closed forms of the channel lists -/

def vertOuts (G : Graph XV XE) : Nat → Nat → Nat → List Chan
  | 0,     _, _ => []
  | k + 1, t, v =>
    (G.nbrs v).map (Chan.c t v) ++
      Chan.q t v :: (if k = 0 then [Chan.o v] else vertOuts G k (t + 1) v)

def vertIns (G : Graph XV XE) : Nat → Nat → Nat → List Chan
  | 0,     _, _ => []
  | k + 1, t, v =>
    (G.nbrs v).map (fun u => Chan.d t u v) ++
      (if k = 0 then [] else Chan.g t v :: vertIns G k (t + 1) v)

def ctrlOuts (G : Graph XV XE) : Nat → Nat → List Chan
  | 0,     _ => []
  | r + 1, t => if r = 0 then [] else G.verts.map (Chan.g t) ++ ctrlOuts G r (t + 1)

def ctrlIns (G : Graph XV XE) : Nat → Nat → List Chan
  | 0,     _ => []
  | r + 1, t => G.verts.map (Chan.q t) ++ (if r = 0 then [] else ctrlIns G r (t + 1))

/-! ### The translation produces exactly these channel lists -/

theorem sendAll_outs (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) :
    ∀ (ns : List Nat) (K : (Proc H Msg)), (sendAll G M t v h ns K).outs = ns.map (Chan.c t v) ++ K.outs
  | [], K => by simp [sendAll]
  | u :: us, K => by simp [sendAll, Proc.outs, sendAll_outs G M t v h us K]

theorem sendAll_ins (G : Graph XV XE) (M : Model XV XE H Msg A) (t v : Nat) (h : H) :
    ∀ (ns : List Nat) (K : (Proc H Msg)), (sendAll G M t v h ns K).ins = K.ins
  | [], K => by simp [sendAll]
  | u :: us, K => by simp [sendAll, Proc.ins, sendAll_ins G M t v h us K]

theorem recvAll_outs (t v : Nat) (X : List Chan) :
    ∀ (ns : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)), (∀ a, (K a).outs = X) →
      (recvAll t v ns acc K).outs = X
  | [], acc, K, h => by simp [recvAll, h]
  | u :: us, acc, K, h => by simp [recvAll, Proc.outs, recvAll_outs t v X us _ K h]

theorem recvAll_ins (t v : Nat) (Y : List Chan) :
    ∀ (ns : List Nat) (acc : List Msg) (K : List Msg → (Proc H Msg)), (∀ a, (K a).ins = Y) →
      (recvAll t v ns acc K).ins = ns.map (fun u => Chan.d t u v) ++ Y
  | [], acc, K, h => by simp [recvAll, h]
  | u :: us, acc, K, h => by simp [recvAll, Proc.ins, recvAll_ins t v Y us _ K h]

theorem vert_outs (G : Graph XV XE) (M : Model XV XE H Msg A) :
    ∀ k t v h, (vert G M k t v h).outs = vertOuts G k t v
  | 0, t, v, h => by simp [vert, vertOuts, Proc.outs]
  | k + 1, t, v, h => by
    simp only [vert]
    rw [sendAll_outs, recvAll_outs t v (Chan.q t v :: (if k = 0 then [Chan.o v] else vertOuts G k (t + 1) v))]
    · simp [vertOuts]
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.outs]
      · simp [hk, Proc.outs, vert_outs G M k (t + 1) v]

theorem vert_ins (G : Graph XV XE) (M : Model XV XE H Msg A) :
    ∀ k t v h, (vert G M k t v h).ins = vertIns G k t v
  | 0, t, v, h => by simp [vert, vertIns, Proc.ins]
  | k + 1, t, v, h => by
    simp only [vert]
    rw [sendAll_ins, recvAll_ins t v (if k = 0 then [] else Chan.g t v :: vertIns G k (t + 1) v)]
    · simp [vertIns]
    · intro a
      by_cases hk : k = 0
      · simp [hk, Proc.ins]
      · simp [hk, Proc.ins, vert_ins G M k (t + 1) v]

theorem parAll_outs : ∀ l : List (Proc H Msg), (parAll l).outs = l.flatMap Proc.outs
  | [] => by simp [parAll, Proc.outs]
  | p :: ps => by simp [parAll, Proc.outs, parAll_outs ps]

theorem parAll_ins : ∀ l : List (Proc H Msg), (parAll l).ins = l.flatMap Proc.ins
  | [] => by simp [parAll, Proc.ins]
  | p :: ps => by simp [parAll, Proc.ins, parAll_ins ps]

theorem ackAll_outs (t : Nat) : ∀ (vs : List Nat) (K : (Proc H Msg)), (ackAll t vs K).outs = K.outs
  | [], K => by simp [ackAll]
  | v :: vs, K => by simp [ackAll, Proc.outs, ackAll_outs t vs K]

theorem ackAll_ins (t : Nat) :
    ∀ (vs : List Nat) (K : (Proc H Msg)), (ackAll t vs K).ins = vs.map (Chan.q t) ++ K.ins
  | [], K => by simp [ackAll]
  | v :: vs, K => by simp [ackAll, Proc.ins, ackAll_ins t vs K]

theorem ctrl_outs (G : Graph XV XE) : ∀ r t, (ctrl (H := H) (Msg := Msg) G r t).outs = ctrlOuts G r t
  | 0, t => by simp [ctrl, ctrlOuts, Proc.outs]
  | r + 1, t => by
    simp only [ctrl]
    rw [ackAll_outs]
    by_cases hr : r = 0
    · simp [hr, ctrlOuts, Proc.outs]
    · simp [hr, ctrlOuts, parAll_outs, Proc.outs, List.flatMap_map, Function.comp_def,
        flatMap_singleton', ctrl_outs G r (t + 1)]

theorem ctrl_ins (G : Graph XV XE) : ∀ r t, (ctrl (H := H) (Msg := Msg) G r t).ins = ctrlIns G r t
  | 0, t => by simp [ctrl, ctrlIns, Proc.ins]
  | r + 1, t => by
    simp only [ctrl]
    rw [ackAll_ins]
    by_cases hr : r = 0
    · simp [hr, ctrlIns, Proc.ins]
    · simp [hr, ctrlIns, parAll_ins, Proc.ins, List.flatMap_map, Function.comp_def,
        flatMap_singleton', ctrl_ins G r (t + 1)]

/-! ### Which channels can occur (round lower bounds) -/

theorem vertOuts_shape (G : Graph XV XE) (v : Nat) : ∀ k t ch, ch ∈ vertOuts G k t v →
    (∃ s u, t ≤ s ∧ ch = Chan.c s v u) ∨ (∃ s, t ≤ s ∧ ch = Chan.q s v) ∨ ch = Chan.o v
  | 0, t, ch, h => by simp [vertOuts] at h
  | k + 1, t, ch, h => by
    simp only [vertOuts, List.mem_append, List.mem_map, List.mem_cons] at h
    rcases h with ⟨u, _, rfl⟩ | rfl | h
    · exact Or.inl ⟨t, u, Nat.le_refl _, rfl⟩
    · exact Or.inr (Or.inl ⟨t, Nat.le_refl _, rfl⟩)
    · by_cases hk : k = 0
      · simp [hk] at h; exact Or.inr (Or.inr h)
      · simp only [hk, ite_false] at h
        rcases vertOuts_shape G v k (t + 1) ch h with ⟨s, u, hs, e⟩ | ⟨s, hs, e⟩ | e
        · exact Or.inl ⟨s, u, by omega, e⟩
        · exact Or.inr (Or.inl ⟨s, by omega, e⟩)
        · exact Or.inr (Or.inr e)

theorem vertIns_shape (G : Graph XV XE) (v : Nat) : ∀ k t ch, ch ∈ vertIns G k t v →
    (∃ s u, t ≤ s ∧ ch = Chan.d s u v) ∨ (∃ s, t ≤ s ∧ ch = Chan.g s v)
  | 0, t, ch, h => by simp [vertIns] at h
  | k + 1, t, ch, h => by
    simp only [vertIns, List.mem_append, List.mem_map] at h
    rcases h with ⟨u, _, rfl⟩ | h
    · exact Or.inl ⟨t, u, Nat.le_refl _, rfl⟩
    · by_cases hk : k = 0
      · simp [hk] at h
      · simp only [hk, ite_false, List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr ⟨t, Nat.le_refl _, rfl⟩
        · rcases vertIns_shape G v k (t + 1) ch h with ⟨s, u, hs, e⟩ | ⟨s, hs, e⟩
          · exact Or.inl ⟨s, u, by omega, e⟩
          · exact Or.inr ⟨s, by omega, e⟩

theorem ctrlOuts_shape (G : Graph XV XE) : ∀ r t ch, ch ∈ ctrlOuts G r t →
    ∃ s v, t ≤ s ∧ ch = Chan.g s v
  | 0, t, ch, h => by simp [ctrlOuts] at h
  | r + 1, t, ch, h => by
    by_cases hr : r = 0
    · simp [ctrlOuts, hr] at h
    · simp only [ctrlOuts, hr, ite_false, List.mem_append, List.mem_map] at h
      rcases h with ⟨v, _, rfl⟩ | h
      · exact ⟨t, v, Nat.le_refl _, rfl⟩
      · obtain ⟨s, v, hs, e⟩ := ctrlOuts_shape G r (t + 1) ch h
        exact ⟨s, v, by omega, e⟩

theorem ctrlIns_shape (G : Graph XV XE) : ∀ r t ch, ch ∈ ctrlIns G r t →
    ∃ s v, t ≤ s ∧ ch = Chan.q s v
  | 0, t, ch, h => by simp [ctrlIns] at h
  | r + 1, t, ch, h => by
    simp only [ctrlIns, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, _, rfl⟩ | h
    · exact ⟨t, v, Nat.le_refl _, rfl⟩
    · by_cases hr : r = 0
      · simp [hr] at h
      · simp only [hr, ite_false] at h
        obtain ⟨s, v, hs, e⟩ := ctrlIns_shape G r (t + 1) ch h
        exact ⟨s, v, by omega, e⟩

/-! ### Duplicate-freeness of each component -/

theorem vertOuts_nodup (G : Graph XV XE) (v : Nat) (hn : (G.nbrs v).Nodup) :
    ∀ k t, (vertOuts G k t v).Nodup
  | 0, t => by simp [vertOuts]
  | k + 1, t => by
    simp only [vertOuts]
    rw [List.nodup_append]
    refine ⟨nodup_map_inj _ (by intro a b h; simpa using h) _ hn, ?_, ?_⟩
    · rw [List.nodup_cons]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ite_false]
        refine ⟨?_, vertOuts_nodup G v hn k (t + 1)⟩
        intro hq
        rcases vertOuts_shape G v k (t + 1) _ hq with ⟨s, u, _, e⟩ | ⟨s, hs, e⟩ | e
        · simp at e
        · simp at e; omega
        · simp at e
    · intro a ha b hb
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      intro hab
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp at hab
      · by_cases hk : k = 0
        · simp [hk] at hb; subst hb; simp at hab
        · simp only [hk, ite_false] at hb
          rcases vertOuts_shape G v k (t + 1) b hb with ⟨s, u', hs, e⟩ | ⟨s, hs, e⟩ | e
          · subst e; simp at hab; omega
          · subst e; simp at hab
          · subst e; simp at hab

theorem vertIns_nodup (G : Graph XV XE) (v : Nat) (hn : (G.nbrs v).Nodup) :
    ∀ k t, (vertIns G k t v).Nodup
  | 0, t => by simp [vertIns]
  | k + 1, t => by
    simp only [vertIns]
    rw [List.nodup_append]
    refine ⟨nodup_map_inj _ (by intro a b h; simpa using h) _ hn, ?_, ?_⟩
    · by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ite_false]
        rw [List.nodup_cons]
        refine ⟨?_, vertIns_nodup G v hn k (t + 1)⟩
        intro hq
        rcases vertIns_shape G v k (t + 1) _ hq with ⟨s, u, _, e⟩ | ⟨s, hs, e⟩
        · simp at e
        · simp at e; omega
    · intro a ha b hb
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      intro hab
      by_cases hk : k = 0
      · simp [hk] at hb
      · simp only [hk, ite_false, List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp at hab
        · rcases vertIns_shape G v k (t + 1) b hb with ⟨s, u', hs, e⟩ | ⟨s, hs, e⟩
          · subst e; simp at hab; omega
          · subst e; simp at hab

theorem verts_nodup (G : Graph XV XE) : G.verts.Nodup := List.nodup_range

theorem ctrlOuts_nodup (G : Graph XV XE) : ∀ r t, (ctrlOuts G r t).Nodup
  | 0, t => by simp [ctrlOuts]
  | r + 1, t => by
    by_cases hr : r = 0
    · simp [ctrlOuts, hr]
    · simp only [ctrlOuts, hr, ite_false]
      rw [List.nodup_append]
      refine ⟨nodup_map_inj _ (by intro a b h; simpa using h) _ (verts_nodup G),
        ctrlOuts_nodup G r (t + 1), ?_⟩
      intro a ha b hb hab
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨s, v', hs, e⟩ := ctrlOuts_shape G r (t + 1) b hb
      subst e; simp at hab; omega

theorem ctrlIns_nodup (G : Graph XV XE) : ∀ r t, (ctrlIns G r t).Nodup
  | 0, t => by simp [ctrlIns]
  | r + 1, t => by
    simp only [ctrlIns]
    rw [List.nodup_append]
    refine ⟨nodup_map_inj _ (by intro a b h; simpa using h) _ (verts_nodup G), ?_, ?_⟩
    · by_cases hr : r = 0
      · simp [hr]
      · simp only [hr, ite_false]; exact ctrlIns_nodup G r (t + 1)
    · intro a ha b hb hab
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
      by_cases hr : r = 0
      · simp [hr] at hb
      · simp only [hr, ite_false] at hb
        obtain ⟨s, v', hs, e⟩ := ctrlIns_shape G r (t + 1) b hb
        subst e; simp at hab; omega

/-- A simple graph: duplicate-free neighbour lists. -/
structure Graph.Simple (G : Graph XV XE) : Prop where
  nodup : ∀ v, (G.nbrs v).Nodup

theorem edges_nodup (G : Graph XV XE) (hG : G.Simple) : G.edges.Nodup := by
  unfold Graph.edges
  refine nodup_flatMap' _ _ (verts_nodup G) ?_ ?_
  · intro u _
    exact nodup_map_inj _ (by intro a b h; simpa using h) _ (hG.nodup u)
  · intro u _ u' _ hu c hc hc'
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨v', _, e⟩ := List.mem_map.mp hc'
    simp at e; exact hu e.1.symm

/-! ### The whole network -/

def netOuts (G : Graph XV XE) (L : Nat) : List Chan :=
  G.verts.flatMap (fun v => vertOuts G L 1 v) ++
  (List.range L).flatMap (fun i => G.edges.map fun e => Chan.d (i + 1) e.1 e.2) ++
  ctrlOuts G L 1

def netIns (G : Graph XV XE) (L : Nat) : List Chan :=
  G.verts.flatMap (fun v => vertIns G L 1 v) ++
  (List.range L).flatMap (fun i => G.edges.map fun e => Chan.c (i + 1) e.1 e.2) ++
  ctrlIns G L 1

theorem network_outs (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) :
    (network G M L).flatMap Proc.outs = netOuts G L := by
  simp [network, netOuts, List.flatMap_append, List.flatMap_map, flatMap_flatMap', flatMap_singleton',
    Function.comp_def, vert_outs, relay, Proc.outs, ctrl_outs]

theorem network_ins (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) :
    (network G M L).flatMap Proc.ins = netIns G L := by
  simp [network, netIns, List.flatMap_append, List.flatMap_map, flatMap_flatMap', flatMap_singleton',
    Function.comp_def, vert_ins, relay, Proc.ins, ctrl_ins]

theorem netOuts_nodup (G : Graph XV XE) (hG : G.Simple) (L : Nat) : (netOuts G L).Nodup := by
  unfold netOuts
  have hA : (G.verts.flatMap (fun v => vertOuts G L 1 v)).Nodup := by
    refine nodup_flatMap' _ _ (verts_nodup G) (fun v _ => vertOuts_nodup G v (hG.nodup v) L 1) ?_
    intro v _ v' _ hv c hc hc'
    rcases vertOuts_shape G v L 1 c hc with ⟨s, u, _, e⟩ | ⟨s, _, e⟩ | e <;>
    rcases vertOuts_shape G v' L 1 c hc' with ⟨s', u', _, e'⟩ | ⟨s', _, e'⟩ | e' <;>
    simp_all
  have hB : ((List.range L).flatMap (fun i => G.edges.map fun e => Chan.d (i + 1) e.1 e.2)).Nodup := by
    refine nodup_flatMap' _ _ List.nodup_range ?_ ?_
    · intro i _
      refine nodup_map_inj _ ?_ _ (edges_nodup G hG)
      intro a b h
      simp at h; exact Prod.ext h.1 h.2
    · intro i _ j _ hij c hc hc'
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨e', _, h⟩ := List.mem_map.mp hc'
      simp at h; omega
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hA, hB, ?_⟩, ctrlOuts_nodup G L 1, ?_⟩
  · intro a ha b hb hab
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
    rcases vertOuts_shape G v L 1 a hv with ⟨s, u, _, e'⟩ | ⟨s, _, e'⟩ | e' <;> subst e' <;> simp at hab
  · intro a ha b hb hab
    obtain ⟨s, v, _, rfl⟩ := ctrlOuts_shape G L 1 b hb
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨v', _, hv⟩ := List.mem_flatMap.mp ha
      rcases vertOuts_shape G v' L 1 a hv with ⟨s, u, _, e'⟩ | ⟨s, _, e'⟩ | e' <;> subst e' <;> simp at hab
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
      simp at hab

theorem netIns_nodup (G : Graph XV XE) (hG : G.Simple) (L : Nat) : (netIns G L).Nodup := by
  unfold netIns
  have hA : (G.verts.flatMap (fun v => vertIns G L 1 v)).Nodup := by
    refine nodup_flatMap' _ _ (verts_nodup G) (fun v _ => vertIns_nodup G v (hG.nodup v) L 1) ?_
    intro v _ v' _ hv c hc hc'
    rcases vertIns_shape G v L 1 c hc with ⟨s, u, _, e⟩ | ⟨s, _, e⟩ <;>
    rcases vertIns_shape G v' L 1 c hc' with ⟨s', u', _, e'⟩ | ⟨s', _, e'⟩ <;>
    simp_all
  have hB : ((List.range L).flatMap (fun i => G.edges.map fun e => Chan.c (i + 1) e.1 e.2)).Nodup := by
    refine nodup_flatMap' _ _ List.nodup_range ?_ ?_
    · intro i _
      refine nodup_map_inj _ ?_ _ (edges_nodup G hG)
      intro a b h
      simp at h; exact Prod.ext h.1 h.2
    · intro i _ j _ hij c hc hc'
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨e', _, h⟩ := List.mem_map.mp hc'
      simp at h; omega
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hA, hB, ?_⟩, ctrlIns_nodup G L 1, ?_⟩
  · intro a ha b hb hab
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
    rcases vertIns_shape G v L 1 a hv with ⟨s, u, _, e'⟩ | ⟨s, _, e'⟩ <;> subst e' <;> simp at hab
  · intro a ha b hb hab
    obtain ⟨s, v, _, rfl⟩ := ctrlIns_shape G L 1 b hb
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨v', _, hv⟩ := List.mem_flatMap.mp ha
      rcases vertIns_shape G v' L 1 a hv with ⟨s, u, _, e'⟩ | ⟨s, _, e'⟩ <;> subst e' <;> simp at hab
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi
      simp at hab

/-- Every channel occurs in at most one output prefix of the network. -/
theorem network_outs_nodup (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.Simple) :
    ((network G M L).flatMap Proc.outs).Nodup := by
  rw [network_outs]; exact netOuts_nodup G hG L

/-- Every channel occurs in at most one input prefix of the network. -/
theorem network_ins_nodup (G : Graph XV XE) (M : Model XV XE H Msg A) (L : Nat) (hG : G.Simple) :
    ((network G M L).flatMap Proc.ins).Nodup := by
  rw [network_ins]; exact netIns_nodup G hG L

end Mpnn
