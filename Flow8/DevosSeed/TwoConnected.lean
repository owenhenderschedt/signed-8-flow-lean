import Flow8.DevosSeed.Theta
import Flow8.DevosSeed.LinkageSubcubic

/-! Ambient edge-and-vertex selections have the same incidence degrees,
cuts and connectivity as the concrete restricted graph. This allows the
subcubic two-connectivity theorem to apply to any shrubbery subgraph. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

def selectedGraph (A : Finset E) (X : Finset V)
    (hX : ∀ e ∈ A, ∀ b : Bool, G.vertex e b ∈ X) : SignedGraph (↥X) (↥A) where
  vertex e b := ⟨G.vertex e.val b, hX e.val e.property b⟩
  outward e b := G.outward e.val b

theorem underlying_selectedGraph (A : Finset E) (X : Finset V)
    (hX : ∀ e ∈ A, ∀ b : Bool, G.vertex e b ∈ X) :
    (G.selectedGraph A X hX).underlying = (G.underlyingOn (↑A : Set E)).induce (↑X : Set V) := by
  ext u v
  change ((G.selectedGraph A X hX).Adj u v) ↔ (G.underlyingOn (↑A : Set E)).Adj u.val v.val
  constructor
  · rintro ⟨h, e, b, h₁, h₂⟩
    exact ⟨fun he => h (Subtype.ext he), e.val, e.property, b,
      congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  · rintro ⟨h,e,he,b,h₁,h₂⟩
    exact ⟨fun heq => h (congrArg Subtype.val heq), ⟨e,he⟩, b, Subtype.ext h₁, Subtype.ext h₂⟩

theorem degree_selectedGraph (A : Finset E) (X : Finset V)
    (hX : ∀ e ∈ A, ∀ b : Bool, G.vertex e b ∈ X) (v : ↥X) :
    (G.selectedGraph A X hX).degree v = G.subgraphDegree A v.val := by
  classical
  unfold degree subgraphDegree
  simp only [Finset.product_eq_sprod]
  apply Finset.card_bij (fun a _ => (a.1.val,a.2))
  · intro a ha
    obtain ⟨_, ha⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.1.property, Finset.mem_univ _⟩,
      congrArg Subtype.val ha⟩
  · intro a _ b _ he
    have hf := congrArg (fun a : E × Bool => a.1) he
    have hs := congrArg (fun a : E × Bool => a.2) he
    exact Prod.ext (Subtype.ext hf) hs
  · rintro ⟨e,b⟩ h
    obtain ⟨he,h₁⟩ := Finset.mem_filter.mp h
    exact ⟨(⟨e,(Finset.mem_product.mp he).1⟩,b),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext h₁⟩,rfl⟩

/-- A cut in the selected graph counts the same concrete edge IDs as the
ambient cut in the selected edge support. -/
theorem boundary_selectedGraph_card (A : Finset E) (X : Finset V)
    (hX : ∀ e ∈ A, ∀ b : Bool, G.vertex e b ∈ X) (T : Finset (↥X)) :
    ((G.selectedGraph A X hX).boundary T).card =
      (G.boundaryOn A (T.map (Function.Embedding.subtype _))).card := by
  classical
  let K := G.selectedGraph A X hX
  let W := T.map (Function.Embedding.subtype _)
  change (K.boundary T).card = (G.boundaryOn A W).card
  have hmem (v : ↥X) : v.val ∈ W ↔ v ∈ T := by
    simp only [W, Finset.mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨w,hw,he⟩
      exact (Subtype.ext he : w = v) ▸ hw
    · intro h
      exact ⟨v,h,rfl⟩
  apply Finset.card_bij (fun (a : ↥A) _ => a.val)
  · intro e he
    refine G.mem_boundaryOn.mpr ⟨e.property,?_⟩
    have he' := K.mem_boundary_iff.mp he
    simpa only [← hmem, K,selectedGraph] using he'
  · intro a _ b _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heA,heB⟩ := G.mem_boundaryOn.mp he
    refine ⟨⟨e,heA⟩, K.mem_boundary_iff.mpr ?_, rfl⟩
    simpa only [← hmem, K,selectedGraph] using heB

lemma boundaryOn_nonempty_of_reachable {A : Finset E} {W : Finset V} {u v : V}
    (hp : (G.underlyingOn (↑A : Set E)).Reachable u v) (hu : u ∉ W) (hv : v ∈ W) :
    (G.boundaryOn A W).Nonempty := by
  obtain ⟨p,_,_,hpA⟩ := G.exists_actual_path_of_reachable A hp
  obtain ⟨e,he,b,hn,hp⟩ := p.findsCrossing (· ∈ W) hu hv
  refine ⟨e, G.mem_boundaryOn.mpr ⟨hpA e he, ?_⟩⟩
  cases b
  · exact fun h => hn (h.symm ▸ hp)
  · exact fun h => hn (h ▸ hp)

lemma boundaryOn_card_ge_two_of_reachable {A : Finset E} {W : Finset V} {u v : V}
    (hBridge : G.BridgelessOn A) (hp : (G.underlyingOn (↑A : Set E)).Reachable u v)
    (hu : u ∉ W) (hv : v ∈ W) : 2 ≤ (G.boundaryOn A W).card := by
  classical
  have hn := G.boundaryOn_nonempty_of_reachable hp hu hv
  by_contra h
  have h₁ : (G.boundaryOn A W).card = 1 := by
    have hp' := Finset.card_pos.mpr hn
    omega
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp h₁
  have hem : e ∈ G.boundaryOn A W := by rw [he]; simp
  obtain ⟨heA,heC⟩ := G.mem_boundaryOn.mp hem
  have bridge := hBridge e heA
  have hf : (G.boundaryOn (A.erase e) W).Nonempty := by
    by_cases hb : G.vertex e false ∈ W
    · have ht : G.vertex e true ∉ W := fun ht => heC (propext ⟨fun _ => ht, fun _ => hb⟩)
      exact G.boundaryOn_nonempty_of_reachable bridge.symm ht hb
    · have ht : G.vertex e true ∈ W := by
        by_contra hnf
        exact heC (propext ⟨fun hv => (hb hv).elim, fun hv => (hnf hv).elim⟩)
      exact G.boundaryOn_nonempty_of_reachable bridge hb ht
  obtain ⟨f,hf⟩ := hf
  obtain ⟨hfA,hfB⟩ := G.mem_boundaryOn.mp hf
  have hfOrig := G.mem_boundaryOn.mpr ⟨(Finset.mem_erase.mp hfA).2, hfB⟩
  rw [he, Finset.mem_singleton] at hfOrig
  exact (Finset.mem_erase.mp hfA).1 hfOrig

/-- A connected, bridgeless subcubic edge selection on at least three
vertices has the vertex two-connectivity required by the linkage lemmas. -/
theorem twoConnected_of_bridgelessOn {A : Finset E} {X : Finset V}
    (hA : A ⊆ G.edgesInside A X) (hConn : G.ConnectedOn A X) (hSize : 3 ≤ X.card)
    (hD : ∀ v, G.subgraphDegree A v ≤ 3) (hBr : G.BridgelessOn A) :
    Flow8.DevosSeed.Linkage.TwoConnected ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)) := by
  classical
  let hX (e : E) (he : e ∈ A) (b : Bool) : G.vertex e b ∈ X := by
    have h := (G.mem_edgesInside.mp (hA he)).2
    cases b
    · exact h.1
    · exact h.2
  let K := G.selectedGraph A X hX
  rw [← G.underlying_selectedGraph A X hX]
  apply K.underlying_twoConnected_of_subcubic_twoEdgeCuts
  · rw [G.underlying_selectedGraph]
    exact hConn
  · intro u v hne
    let F : Finset V := {u.val,v.val}
    have hF : F.card ≤ 2 := by
      have h := Finset.card_insert_le (a := u.val) ({v.val} : Finset V)
      simpa [F] using h
    have hN : ∃ z ∈ X, z ∉ F := by
      by_contra! hn
      have hle := Finset.card_le_card (show X ⊆ F from fun v hv => hn v hv)
      omega
    obtain ⟨z,hz,hzF⟩ := hN
    refine ⟨⟨z,hz⟩, ?_, ?_⟩
    · intro he
      apply hzF
      exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val he))
    · intro he
      apply hzF
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val he)))
  · intro v
    rw [G.degree_selectedGraph]
    exact hD v.val
  · intro T hT hProper
    obtain ⟨u,hu⟩ := hT
    have hN : ∃ v, v ∉ T := by
      by_contra! hn
      exact hProper (Finset.eq_univ_of_forall hn)
    obtain ⟨v,hv⟩ := hN
    let W := T.map (Function.Embedding.subtype _)
    have hUv : u.val ∈ W := Finset.mem_map.mpr ⟨u,hu,rfl⟩
    have hVv : v.val ∉ W := by
      intro he
      obtain ⟨w,hw,heq⟩ := Finset.mem_map.mp he
      exact hv ((Subtype.ext heq) ▸ hw)
    have hReach := G.reachable_of_connectedOn hConn v.property u.property
    rw [G.boundary_selectedGraph_card]
    exact G.boundaryOn_card_ge_two_of_reachable hBr hReach hVv hUv

end Flow8.SignedGraph
