import Flow8.TwoShoreNormalize
import Flow8.CutGeometry
import Flow8.ShoreBridge

/-! Geometry of a shore's internal graph and of the cut edges attached to it. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)
variable {S : Finset V}

def portAt (e : G.Ports S) : LeftShore S :=
  ⟨G.vertex e.val (G.leftEnd S e.val), G.leftEnd_mem S e⟩

private lemma leftEnd_eq_of_mem (e : G.Ports S) (b : Bool) (h : G.vertex e.val b ∈ S) :
    b = G.leftEnd S e.val := by
  have hn := G.rightEnd_notMem S e
  cases b <;> cases he : G.leftEnd S e.val <;> simp_all

private lemma end_notMem_of_far (e : G.Ports S) (a : Bool) (h : G.vertex e.val a ∈ S) :
    G.vertex e.val (!a) ∉ S := by
  rw [G.leftEnd_eq_of_mem e a h]
  exact G.rightEnd_notMem S e

private lemma mem_boundary_of_end (e : E) (b : Bool)
    (h : G.vertex e b ∈ S) (hn : G.vertex e (!b) ∉ S) :
    e ∈ G.boundary S := by
  rw [G.mem_boundary_iff]
  intro he
  cases b
  · exact hn (he ▸ h)
  · exact hn (he.symm ▸ h)

private def liftVertices (Y : Finset (LeftShore S)) : Finset V :=
  Y.map (Function.Embedding.subtype _)

omit [DecidableEq V] in
private lemma liftVertices_subset (Y : Finset (LeftShore S)) : liftVertices Y ⊆ S := by
  intro v hv
  rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
  exact w.property

omit [DecidableEq V] in
private lemma mem_liftVertices (Y : Finset (LeftShore S)) (v : LeftShore S) :
    v.val ∈ liftVertices Y ↔ v ∈ Y :=
  Finset.mem_map' (Function.Embedding.subtype _)

omit [DecidableEq V] in
private lemma liftVertices_ssubset (Y : Finset (LeftShore S)) (h : Y ≠ Finset.univ) :
    liftVertices Y ⊂ S := by
  apply lt_of_le_of_ne (liftVertices_subset Y)
  intro he
  apply h
  apply Finset.eq_univ_of_forall
  intro v
  exact (mem_liftVertices Y v).mp (he.symm ▸ v.property)

/-- The boundary of a set inside a shore, measured in the internal graph,
is the intersection of the two complementary ambient boundaries. -/
theorem leftShoreGraph_boundary_map [DecidableEq E] (Y : Finset (LeftShore S)) :
    ((G.leftShoreGraph S).boundary Y).map (Function.Embedding.subtype _) =
      (G.boundary (liftVertices Y)) ∩ (G.boundary (S \ liftVertices Y)) := by
  classical
  ext e
  let U := liftVertices Y
  have hU := liftVertices_subset Y
  rw [Finset.mem_inter, G.mem_boundary_iff, G.mem_boundary_iff]
  by_cases h0 : G.vertex e false ∈ S <;> by_cases h1 : G.vertex e true ∈ S
  · let f : G.LeftInternal S := ⟨e, h0, h1⟩
    change (Function.Embedding.subtype _ f) ∈ _ ↔ _
    rw [Finset.mem_map', (G.leftShoreGraph S).mem_boundary_iff]
    rw [← mem_liftVertices Y, ← mem_liftVertices Y]
    change ((G.vertex e false ∈ U) ≠ (G.vertex e true ∈ U)) ↔ _
    by_cases hua : G.vertex e false ∈ U <;> by_cases hub : G.vertex e true ∈ U <;>
      simp_all [Finset.mem_sdiff, U]
  · have hn : G.vertex e true ∉ U := fun h => h1 (hU h)
    constructor
    · intro h
      obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp h
      exact (h1 f.property.2).elim
    · rintro ⟨hab, hfar⟩
      have hm : G.vertex e false ∈ U := by
        by_contra h
        exact hab (propext ⟨fun h' => (h h').elim, fun h' => (hn h').elim⟩)
      apply (hfar _).elim
      simp [Finset.mem_sdiff, h0, h1, hm, U] at *
  · have hn : G.vertex e false ∉ U := fun h => h0 (hU h)
    constructor
    · intro h
      obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp h
      exact (h0 f.property.1).elim
    · rintro ⟨hab, hfar⟩
      have hm : G.vertex e true ∈ U := by
        by_contra h
        exact hab (propext ⟨fun h' => (hn h').elim, fun h' => (h h').elim⟩)
      apply (hfar _).elim
      simp [Finset.mem_sdiff, h0, h1, hm, U] at *
  · have ha : G.vertex e false ∉ U := fun h => h0 (hU h)
    have hb : G.vertex e true ∉ U := fun h => h1 (hU h)
    constructor
    · intro h
      obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp h
      exact (h0 f.property.1).elim
    · rintro ⟨hab, hfar⟩
      exact (hab (propext ⟨fun h' => (ha h').elim, fun h' => (hb h').elim⟩)).elim

theorem cutPiece_internal_boundary_ge_two [Fintype V] (hc : G.underlying.Connected)
    (hP : G.CutPiece S) (hsize : (G.boundary S).card = 2)
    (Y : Finset (LeftShore S)) (hY : Y.Nonempty) (hproper : Y ≠ Finset.univ) :
    2 ≤ ((G.leftShoreGraph S).boundary Y).card := by
  classical
  have he := congrArg Finset.card (G.leftShoreGraph_boundary_map Y)
  rw [Finset.card_map] at he
  rw [he]
  exact G.double_internal_cut_ge_two hc hP hsize hY.map (liftVertices_ssubset Y hproper)

theorem cutPiece_leftShoreGraph_bridgeless [Fintype V] (hc : G.underlying.Connected)
    (hP : G.CutPiece S) (hsize : (G.boundary S).card = 2) :
    ∀ Y : Finset (LeftShore S), ((G.leftShoreGraph S).boundary Y).card ≠ 1 := by
  classical
  intro Y h
  have hnon : Y.Nonempty := by
    by_contra h'
    have he := Finset.not_nonempty_iff_eq_empty.mp h'
    simp [he, boundary] at h
  have hp : Y ≠ Finset.univ := by
    intro he
    simp [he, boundary] at h
  have htwo := G.cutPiece_internal_boundary_ge_two hc hP hsize Y hnon hp
  omega

/-- When no port is on this internal shore, its boundary is also its
ambient boundary. -/
theorem leftShoreGraph_boundary_of_noPort (Y : Finset (LeftShore S))
    (hno : ∀ e : G.Ports S, G.portAt e ∉ Y) :
    ((G.leftShoreGraph S).boundary Y).card = (G.boundary (liftVertices Y)).card := by
  classical
  have hm := G.leftShoreGraph_boundary_map Y
  have hsub : G.boundary (liftVertices Y) ⊆ G.boundary (S \ liftVertices Y) := by
    intro e he
    rw [G.mem_boundary_iff] at he ⊢
    have hU := liftVertices_subset Y
    have hlocal (b : Bool) (hb : G.vertex e b ∈ liftVertices Y) :
        G.vertex e (!b) ∈ S := by
      by_contra hf
      let f : G.Ports S := ⟨e, G.mem_boundary_of_end e b (hU hb) hf⟩
      have hleft := G.leftEnd_eq_of_mem f b (hU hb)
      apply hno f
      apply (mem_liftVertices Y _).mp
      change G.vertex e (G.leftEnd S e) ∈ liftVertices Y
      rwa [← hleft]
    by_cases h₀ : G.vertex e false ∈ liftVertices Y
    · have h₁ : G.vertex e true ∉ liftVertices Y := fun hh => he (propext ⟨fun _ => hh, fun _ => h₀⟩)
      have hs := hlocal false h₀
      change G.vertex e true ∈ S at hs
      simp [Finset.mem_sdiff, h₀, h₁, hs, hU h₀]
    · have h₁ : G.vertex e true ∈ liftVertices Y := by
        by_contra hh
        exact he (propext ⟨fun h => (h₀ h).elim, fun h => (hh h).elim⟩)
      have hs := hlocal true h₁
      change G.vertex e false ∈ S at hs
      simp [Finset.mem_sdiff, h₀, h₁, hs, hU h₁]
  rw [Finset.inter_eq_left.mpr hsub] at hm
  exact (Finset.card_map _).symm.trans (congrArg Finset.card hm)

theorem cutPiece_internal_boundary_ge_three_off_ports [Fintype V] (hc : G.underlying.Connected)
    (hP : G.CutPiece S) (Y : Finset (LeftShore S)) (hY : Y.Nonempty)
    (hproper : Y ≠ Finset.univ) (hno : ∀ e : G.Ports S, G.portAt e ∉ Y) :
    3 ≤ ((G.leftShoreGraph S).boundary Y).card := by
  rw [G.leftShoreGraph_boundary_of_noPort Y hno]
  exact G.small_shore_strict_boundary_ge_three hc hP hY.map (liftVertices_ssubset Y hproper)

omit [Fintype E] in
lemma leftShoreGraph_unbalanced_iff :
    (¬ ∃ s, (G.leftShoreGraph S).SwitchesPositive Finset.univ s) ↔
    (¬ ∃ s, G.SwitchesPositive S s) := by
  constructor
  · intro hn ⟨s, hs⟩
    exact hn ⟨fun v => s v.val, G.switchesPositive_leftShoreGraph S s hs⟩
  · intro hn ⟨s, hs⟩
    let ext : V → ℤ := fun v => if hv : v ∈ S then s ⟨v,hv⟩ else 1
    apply hn
    refine ⟨ext, ?_, ?_⟩
    · intro v hv
      simpa [ext, hv] using hs.1 ⟨v,hv⟩ (Finset.mem_univ _)
    · intro e h0 h1
      let f : G.LeftInternal S := ⟨e, h0, h1⟩
      have hz := hs.2 f (Finset.mem_univ _) (Finset.mem_univ _)
      simpa [ext, h0, h1, leftShoreGraph, sign] using hz

/-- A lone incidence at a vertex belongs to a crossing edge, not a loop. -/
theorem boundary_singleton_of_degree_one (v : V) (hd : G.degree v = 1) :
    (G.boundary {v}).card = 1 := by
  classical
  let D := Finset.univ.filter fun a : Incidence E => G.atVertex a = v
  obtain ⟨⟨e, b⟩, hD⟩ := Finset.card_eq_one.mp hd
  change D = {(e,b)} at hD
  have hDb : (e,b) ∈ D := by simp [hD]
  have hb : G.vertex e b = v := (Finset.mem_filter.mp hDb).2
  have hfar : G.vertex e (!b) ≠ v := by
    intro hf
    have hm : (e,!b) ∈ D := by simp [D, atVertex, hf]
    rw [hD, Finset.mem_singleton] at hm
    have hbad := congrArg Prod.snd hm
    cases b <;> contradiction
  have hboundary : G.boundary {v} = {e} := by
    ext f
    rw [Finset.mem_singleton]
    constructor
    · intro hf
      let a : G.Ports {v} := ⟨f, hf⟩
      have h := G.leftEnd_mem {v} a
      have hi : (f,G.leftEnd {v} f) ∈ D := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, Finset.mem_singleton.mp h⟩
      rw [hD, Finset.mem_singleton] at hi
      exact congrArg Prod.fst hi
    · intro he
      subst f
      exact G.mem_boundary_of_end e b (by simpa using hb) (by simpa using hfar)
  simp [hboundary]

/-- The two boundary incidences of a cubic double cut-piece belong to
distinct vertices of its internal graph. -/
theorem cutPiece_portAt_injective [Fintype V] (hc : G.underlying.Connected)
    (hcubic : G.Cubic) (hP : G.CutPiece S) (hsize : (G.boundary S).card = 2) :
    Function.Injective (G.portAt (S := S)) := by
  classical
  let X := G.presentTwoShore S hsize
  have hXC : X.graph.Cubic := (G.cubic_presentTwoShore_iff S hsize).mpr hcubic
  have hdistinct : X.lport false ≠ X.lport true := by
    intro he
    let v := X.lport false
    have hdeg := X.degree_cap_left false v
    rw [TwoShore.degree_cap_coincident X.left X.lport X.lout false v rfl he.symm, hXC] at hdeg
    have h₁ : X.left.degree v = 1 := by omega
    have h₁' := X.left.boundary_singleton_of_degree_one v h₁
    exact G.cutPiece_leftShoreGraph_bridgeless hc hP hsize {v} h₁'
  intro a b hab
  obtain ⟨i, rfl⟩ := (G.portEquiv S hsize).surjective a
  obtain ⟨j, rfl⟩ := (G.portEquiv S hsize).surjective b
  have h : X.lport i = X.lport j := hab
  have he : i = j := by cases i <;> cases j <;> simp_all
  rw [he]

def shorePortSign (e : G.Ports S) : ℤ := G.sign e.val (G.leftEnd S e.val)

/-- Restore a local integer flow with two boundary edges using their
original edge values and incidence orientations. -/
theorem localFlow_of_shore_solution [Fintype V] (hsize : (G.boundary S).card = 2)
    (k : ℕ) (f : G.LeftInternal S → ℤ) (p : G.Ports S → ℤ)
    (hf : ∀ e, InRange k (f e)) (hp : ∀ e, InRange k (p e))
    (hnet : ∀ v : LeftShore S, (G.leftShoreGraph S).net f v +
      (∑ e : G.Ports S, if G.portAt e = v then G.shorePortSign e * p e else 0) = 0) :
    ∃ x, G.LocalFlow (↑S : Set V) k x ∧ (∀ e : G.Ports S, x e.val = p e) := by
  classical
  let X := G.presentTwoShore S hsize
  let ep := G.portEquiv S hsize
  let ee := G.shoreEdges S hsize
  let vv := shoreVertices S
  let y := TwoShore.joinValues f (fun (_ : G.RightInternal S) => 0) (p ∘ ep)
  let x : E → ℤ := y ∘ ee.symm
  have hInt (a : G.LeftInternal S) : x a.val = f a := by
    change x (ee (.inl a)) = _
    simp [x, y, TwoShore.joinValues]
  have hPort (e : G.Ports S) : x e.val = p e := by
    obtain ⟨b, rfl⟩ := ep.surjective e
    change x (ee (.inr (.inr b))) = _
    simp [x, y, TwoShore.joinValues]
  refine ⟨x, ⟨?_, ?_⟩, hPort⟩
  · intro v hv
    let u : LeftShore S := ⟨v, hv⟩
    change G.net x (vv (.inl u)) = 0
    rw [← G.net_swapEnds (G.swapAtPorts S) x,
      ← G.reindex_presentTwoShore S hsize]
    change (X.graph.reindex vv ee).net (y ∘ ee.symm) (vv (.inl u)) = 0
    rw [X.graph.net_reindex vv ee, X.net_graph_left]
    have hsum := ep.sum_comp (fun e : G.Ports S =>
      if G.portAt e = u then G.shorePortSign e * p e else 0)
    change (∑ b : Bool, if X.lport b = u then
        (if X.lout b then 1 else -1) * (p ∘ ep) b else 0) =
      (∑ e : G.Ports S, if G.portAt e = u then G.shorePortSign e * p e else 0) at hsum
    rw [hsum]
    exact hnet u
  · intro e he
    obtain ⟨j, rfl⟩ := ee.surjective e
    rcases j with j | (j | j)
    · change InRange k (x j.val)
      rw [hInt]
      exact hf j
    · obtain ⟨b, hb⟩ := he
      change G.vertex j.val b ∈ S at hb
      exfalso
      cases b
      · exact j.property.1 hb
      · exact j.property.2 hb
    · change InRange k (x (ep j).val)
      rw [hPort]
      exact hp (ep j)

end Flow8.SignedGraph
