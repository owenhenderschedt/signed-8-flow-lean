import Flow8.DevosSeed.Claim4Cut
import Flow8.DevosSeed.PathHull
import Flow8.DevosSeed.ConcretePath
import Flow8.DevosSeed.ClaimEightShape

/-! The terminal hull and its uniquely attached branches. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private lemma unique_extra_at_reserved
    {A N : Finset E} (hNA : N ⊆ A) {v : V}
    (hN : 2 ≤ G.subgraphDegree N v) (hA : G.subgraphDegree A v ≤ 3)
    {e f : E} {b c : Bool}
    (he : e ∈ A) (hf : f ∈ A) (heN : e ∉ N) (hfN : f ∉ N)
    (hb : G.vertex e b = v) (hc : G.vertex f c = v) : e = f := by
  have hsmall := G.subgraphDegree_mono hNA v
  have h2 : G.subgraphDegree N v = 2 := by
    by_contra h
    have hEq : G.subgraphDegree N v = G.subgraphDegree A v := by omega
    exact heN (G.endpoint_mem_of_same_subgraphDegree hNA he b (hb ▸ hEq))
  exact congrArg Prod.fst (G.other_incidence_unique hNA h2 hA he hf heN hfN hb hc)

theorem exists_terminal_hull
    {A : Finset E} (hA : ∀ v, G.subgraphDegree A v ≤ 3)
    (X : Finset V) (hConn : G.ConnectedOn (G.edgesInside A X) X)
    (x₀ x₁ : V) (hx : x₀ ≠ x₁)
    (hport₀ : ∃ e b, G.CrossIncidence A X e b ∧ G.vertex e b = x₀)
    (hport₁ : ∃ e b, G.CrossIncidence A X e b ∧ G.vertex e b = x₁) :
    ∃ Y ⊆ X, x₀ ∈ Y ∧ x₁ ∈ Y ∧
      (∀ v ∈ Y, ∃ p : G.ActualWalk x₀ x₁, p.vertices.Nodup ∧
        (∀ e ∈ p.edges, e ∈ G.edgesInside A X) ∧
        (∀ u ∈ p.vertices, u ∈ X) ∧ v ∈ p.vertices) ∧
      (∀ e f b c, G.CrossIncidence A Y e b → G.CrossIncidence A Y f c →
        G.BranchLink A (X \ Y) (G.vertex e (!b)) (G.vertex f (!c)) → e = f) := by
  classical
  obtain ⟨e₀,b₀,he₀,ep₀⟩ := hport₀
  obtain ⟨e₁,b₁,he₁,ep₁⟩ := hport₁
  have hx₀ : x₀ ∈ X := ep₀ ▸ he₀.2.1
  have hx₁ : x₁ ∈ X := ep₁ ▸ he₁.2.1
  let K := G.branchGraph A X
  let a : LeftShore X := ⟨x₀,hx₀⟩
  let b : LeftShore X := ⟨x₁,hx₁⟩
  have hInclusion : G.edgesInside A X ⊆ A := Finset.filter_subset _ _
  have hKC : K.Connected := by
    let g : ((G.underlyingOn (↑(G.edgesInside A X) : Set E)).induce (↑X : Set V)) →g K :=
      { toFun := id
        map_rel' := by
          rintro u v ⟨hn,e,he,i,hu,hv⟩
          exact ⟨hn,e,hInclusion he,i,hu,hv⟩ }
    exact hConn.map g Function.surjective_id
  let H := pathHull K a b
  let J : LeftShore X ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let Y := H.map J
  have hYX : Y ⊆ X := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hv
    exact z.property
  have hY (v : LeftShore X) : v.val ∈ Y ↔ v ∈ H := Finset.mem_map' J
  have haH : a ∈ H := by
    obtain ⟨p,hp⟩ := (hKC a b).exists_isPath
    exact (mem_pathHull K).mpr ⟨p,hp,p.start_mem_support⟩
  have hbH : b ∈ H := (pathHull_terminals K haH).2
  have hy₀ : x₀ ∈ Y := (hY a).mpr haH
  have hy₁ : x₁ ∈ Y := (hY b).mpr hbH
  have hLift (v : LeftShore X) (hv : v ∈ H) :
      ∃ p : G.ActualWalk x₀ x₁, p.vertices.Nodup ∧ p.edges.Nodup ∧
        (∀ e ∈ p.edges, e ∈ G.edgesInside A Y) ∧ v.val ∈ p.vertices := by
    obtain ⟨p,hp,hpv⟩ := (mem_pathHull K).mp hv
    let proj : K →g G.underlyingOn (↑A : Set E) := ⟨Subtype.val,fun h => h⟩
    obtain ⟨t,htV,htE,htA⟩ := G.exists_lift_supported_walk A (p.map proj)
    have hh : (p.map proj).IsPath := hp.map Subtype.val_injective
    have htY (w : V) (hw : w ∈ t.vertices) : w ∈ Y := by
      rw [htV,Walk.support_map,List.mem_map] at hw
      obtain ⟨d,hd,rfl⟩ := hw
      exact (hY d).mpr ((mem_pathHull K).mpr ⟨p,hp,hd⟩)
    refine ⟨t,htV ▸ hh.support_nodup, ?_,?_,?_⟩
    · apply List.Nodup.of_map G.unorderedEnds
      rw [htE]
      exact hh.isTrail.edges_nodup
    · intro e he
      exact G.mem_edgesInside.mpr ⟨htA e he,
        htY _ (t.end_mem_vertices_of_edge he false),
        htY _ (t.end_mem_vertices_of_edge he true)⟩
    · rw [htV,Walk.support_map]
      exact List.mem_map_of_mem hpv
  let N := G.edgesInside A Y ∪ G.boundaryOn A X
  have hNA : N ⊆ A := Finset.union_subset (Finset.filter_subset _ _)
    (fun e he => (G.mem_boundaryOn.mp he).1)
  have hRes (v : V) (hv : v ∈ Y) : 2 ≤ G.subgraphDegree N v := by
    let u : LeftShore X := ⟨v,hYX hv⟩
    obtain ⟨p,hp,hpe,hpY,hvp⟩ := hLift u ((hY u).mp hv)
    have hPD := G.actual_path_degree p hp hpe v
    change v ∈ p.vertices at hvp
    simp only [hvp,if_true] at hPD
    have hSub : p.edges.toFinset ⊆ N :=
      fun e he => Finset.mem_union_left _ (hpY e (List.mem_toFinset.mp he))
    by_cases hv₀ : x₀ = v
    · have hnot : x₁ ≠ v := fun he => hx (hv₀.trans he.symm)
      have hep : e₀ ∉ p.edges := by
        intro he
        have heX := G.mem_edgesInside.mp (hpY e₀ he)
        apply he₀.2.2
        cases b₀
        · exact hYX heX.2.2
        · exact hYX heX.2.1
      have hds : Disjoint ({e₀} : Finset E) p.edges.toFinset := by simpa using hep
      have hdeg1 : G.subgraphDegree {e₀} v = 1 := by
        rw [G.subgraphDegree_singleton]
        have hvp' : G.vertex e₀ b₀ = v := ep₀.trans hv₀
        have hvp'' : G.vertex e₀ (!b₀) ≠ v := fun h => he₀.2.2 (h.symm ▸ hYX hv)
        cases b₀ <;> simp_all
      have hN := G.subgraphDegree_mono
        (show ({e₀} : Finset E) ∪ p.edges.toFinset ⊆ N from
          Finset.union_subset (Finset.singleton_subset_iff.mpr
            (Finset.mem_union_right _ (he₀.mem_boundaryOn G))) hSub) v
      rw [G.subgraphDegree_union hds,hdeg1] at hN
      simp [hv₀,hnot] at hPD
      omega
    · by_cases hv₁ : x₁ = v
      · have hep : e₁ ∉ p.edges := by
          intro he
          have heX := G.mem_edgesInside.mp (hpY e₁ he)
          apply he₁.2.2
          cases b₁
          · exact hYX heX.2.2
          · exact hYX heX.2.1
        have hds : Disjoint ({e₁} : Finset E) p.edges.toFinset := by simpa using hep
        have hdeg1 : G.subgraphDegree {e₁} v = 1 := by
          rw [G.subgraphDegree_singleton]
          have hvp' : G.vertex e₁ b₁ = v := ep₁.trans hv₁
          have hvp'' : G.vertex e₁ (!b₁) ≠ v := fun h => he₁.2.2 (h.symm ▸ hYX hv)
          cases b₁ <;> simp_all
        have hN := G.subgraphDegree_mono
          (show ({e₁} : Finset E) ∪ p.edges.toFinset ⊆ N from
            Finset.union_subset (Finset.singleton_subset_iff.mpr
              (Finset.mem_union_right _ (he₁.mem_boundaryOn G))) hSub) v
        rw [G.subgraphDegree_union hds,hdeg1] at hN
        simp [hv₀,hv₁] at hPD
        omega
      · have hN := G.subgraphDegree_mono hSub v
        simp [hv₀,hv₁] at hPD
        omega
  have hAtt (e f : E) (c d : Bool)
      (he : G.CrossIncidence A Y e c) (hf : G.CrossIncidence A Y f d)
      (hh : G.BranchLink A (X \ Y) (G.vertex e (!c)) (G.vertex f (!d))) : e = f := by
    obtain ⟨heD,hfD,⟨p⟩⟩ := hh
    let D := X \ Y
    let m (v : LeftShore D) : LeftShore X := ⟨v.val,(Finset.mem_sdiff.mp v.property).1⟩
    let M : G.branchGraph A D →g K := ⟨m,fun h => h⟩
    let u : LeftShore X := ⟨G.vertex e c,hYX he.2.1⟩
    let v : LeftShore X := ⟨G.vertex f d,hYX hf.2.1⟩
    have hu : u ∈ H := (hY u).mp he.2.1
    have hv : v ∈ H := (hY v).mp hf.2.1
    have heN : G.vertex e (!c) ∉ Y := (Finset.mem_sdiff.mp heD).2
    have hfN : G.vertex f (!d) ∉ Y := (Finset.mem_sdiff.mp hfD).2
    have heA : K.Adj (m ⟨_,heD⟩) u := by
      refine ⟨?_,e,he.1,!c,rfl,?_⟩
      · intro h
        change G.vertex e (!c) = G.vertex e c at h
        exact heN (h.symm ▸ he.2.1)
      · change G.vertex e (!(!c)) = G.vertex e c
        simp
    have hfA : K.Adj (m ⟨_,hfD⟩) v := by
      refine ⟨?_,f,hf.1,!d,rfl,?_⟩
      · intro h
        change G.vertex f (!d) = G.vertex f d at h
        exact hfN (h.symm ▸ hf.2.1)
      · change G.vertex f (!(!d)) = G.vertex f d
        simp
    have hsame : u = v := by
      apply pathHull_attachment_unique K hu hv
        (fun h => heN ((hY _).mpr h)) heA hfA (p.map M)
      intro w hw hW
      rw [Walk.support_map,List.mem_map] at hw
      obtain ⟨z,hz,rfl⟩ := hw
      exact (Finset.mem_sdiff.mp z.property).2 ((hY _).mpr hW)
    have no (g : E) (i : Bool) (h : G.CrossIncidence A Y g i)
        (hi : G.vertex g (!i) ∈ X) : g ∉ N := by
      intro hN
      rcases Finset.mem_union.mp hN with hY' | hX'
      · have hh := (G.mem_edgesInside.mp hY').2
        apply h.2.2
        cases i
        · exact hh.2
        · exact hh.1
      · have hh := (G.mem_boundaryOn.mp hX').2
        have hn := hYX h.2.1
        apply hh
        cases i
        · exact propext ⟨fun _ => hi,fun _ => hn⟩
        · exact propext ⟨fun _ => hn,fun _ => hi⟩
    exact G.unique_extra_at_reserved hNA (hRes _ he.2.1) (hA _) he.1 hf.1
      (no e c he (Finset.mem_sdiff.mp heD).1) (no f d hf (Finset.mem_sdiff.mp hfD).1)
      rfl (congrArg Subtype.val hsame).symm
  refine ⟨Y,hYX,hy₀,hy₁,?_,hAtt⟩
  intro v hv
  let d : LeftShore X := ⟨v,hYX hv⟩
  obtain ⟨p,hPV,hPE,hp,hvP⟩ := hLift d ((hY d).mp hv)
  refine ⟨p,hPV,?_,?_,hvP⟩
  · intro e he
    obtain ⟨h₀,h₁,h₂⟩ := G.mem_edgesInside.mp (hp e he)
    exact G.mem_edgesInside.mpr ⟨h₀,hYX h₁,hYX h₂⟩
  · intro u hu
    obtain ⟨e,he,b,hEq⟩ := p.exists_incidence_of_mem_vertices_of_ne_nil
      (p.edges_ne_nil_of_endpoints_ne hx) hu
    have hEnds := (G.mem_edgesInside.mp (hp e he)).2
    exact hEq ▸ (by cases b; exact hYX hEnds.1; exact hYX hEnds.2)

/-- A branch disjoint from the terminal path hull is connected to the
hull by exactly one concrete internal edge. -/
theorem exists_terminal_branch
    {A : Finset E} (hA : ∀ v, G.subgraphDegree A v ≤ 3)
    (X : Finset V) (hConn : G.ConnectedOn (G.edgesInside A X) X)
    (x₀ x₁ : V) (hx : x₀ ≠ x₁)
    (hport₀ : ∃ e b, G.CrossIncidence A X e b ∧ G.vertex e b = x₀)
    (hport₁ : ∃ e b, G.CrossIncidence A X e b ∧ G.vertex e b = x₁)
    (r : V) (hr : r ∈ X)
    (hNo : ¬ ∃ p : G.ActualWalk x₀ x₁, p.vertices.Nodup ∧
      (∀ e ∈ p.edges, e ∈ G.edgesInside A X) ∧
      (∀ v ∈ p.vertices, v ∈ X) ∧ r ∈ p.vertices) :
    ∃ U ⊂ X, r ∈ U ∧ x₀ ∉ U ∧ x₁ ∉ U ∧
      ∃ f b, f ∈ G.edgesInside A X ∧ G.vertex f b ∈ U ∧
        G.vertex f (!b) ∈ X \ U ∧ G.boundaryOn (G.edgesInside A X) U = {f} := by
  classical
  obtain ⟨Y,hYX,h₀,h₁,hY,hAtt⟩ := G.exists_terminal_hull hA X hConn x₀ x₁ hx hport₀ hport₁
  have hNot : r ∉ Y := fun h => hNo (hY r h)
  let D := X \ Y
  let U := D.filter (fun v => G.BranchLink A D r v)
  have hU (v : V) : v ∈ U ↔ G.BranchLink A D r v := by
    constructor
    · exact fun hv => (Finset.mem_filter.mp hv).2
    · exact fun hv => Finset.mem_filter.mpr ⟨hv.2.choose,hv⟩
  have hrD : r ∈ D := Finset.mem_sdiff.mpr ⟨hr,hNot⟩
  have hrU : r ∈ U := (hU r).mpr ⟨hrD,hrD,.refl _⟩
  have hUD : U ⊆ D := Finset.filter_subset _ _
  have hUX : U ⊆ X := hUD.trans Finset.sdiff_subset
  have h₀' : x₀ ∉ U := fun h => (Finset.mem_sdiff.mp (hUD h)).2 h₀
  have h₁' : x₁ ∉ U := fun h => (Finset.mem_sdiff.mp (hUD h)).2 h₁
  have hS : U ⊂ X := (Finset.ssubset_iff_of_subset hUX).mpr ⟨x₀,hYX h₀,h₀'⟩
  have hCut := G.boundaryOn_nonempty_of_reachable
    (G.reachable_of_connectedOn hConn (hYX h₀) hr) h₀' hrU
  have reaches (f : E) (b : Bool) (hf : G.CrossIncidence (G.edgesInside A X) U f b) :
      G.vertex f (!b) ∈ Y := by
    by_contra hn
    have he := G.mem_edgesInside.mp hf.1
    have hb : G.vertex f (!b) ∈ X := by cases b; exact he.2.2; exact he.2.1
    have heD := G.branchLink_edge he.1 b (hUD hf.2.1) (Finset.mem_sdiff.mpr ⟨hb,hn⟩)
    exact hf.2.2 ((hU _).mpr (((hU _).mp hf.2.1).trans G heD))
  obtain ⟨f,hf⟩ := hCut
  obtain ⟨b,hfb⟩ := G.exists_crossIncidence hf
  refine ⟨U,hS,hrU,h₀',h₁',f,b,hfb.1,hfb.2.1,Finset.mem_sdiff.mpr
    ⟨hYX (reaches f b hfb),hfb.2.2⟩,?_⟩
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hf)
  intro g hg
  obtain ⟨c,hgc⟩ := G.exists_crossIncidence hg
  have inner {g : E} {i : Bool} (hh : G.CrossIncidence (G.edgesInside A X) U g i) :
      G.CrossIncidence A Y g (!i) := by
    refine ⟨(G.mem_edgesInside.mp hh.1).1,reaches g i hh,?_⟩
    simpa using (Finset.mem_sdiff.mp (hUD hh.2.1)).2
  have hl := ((hU _).mp hgc.2.1).symm G
  have hr := (hU _).mp hfb.2.1
  exact Finset.mem_singleton.mpr (hAtt g f (!c) (!b) (inner hgc) (inner hfb)
    (by simpa using hl.trans G hr))

end Flow8.SignedGraph
