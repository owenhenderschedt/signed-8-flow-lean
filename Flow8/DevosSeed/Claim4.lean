import Flow8.DevosSeed.Claim4Cut
import Flow8.DevosSeed.PathHull
import Flow8.DevosSeed.ConcretePath

/-! Claim 4 of DeVos et al., Lemma 6.13. The proof uses the hull of all
terminal-to-terminal paths, rather than splitting into bridge blocks. -/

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

/-- Between distinct endpoints of the boundary of a balanced connected
shore of size at most three, there is an internal concrete path through
a vertex of ambient degree two. -/
theorem exists_degreeTwo_path_of_balanced_shore
    {A : Finset E} (hA : G.ShrubberyOn A) (hBr : G.BridgelessOn A)
    (X : Finset V) (hConn : G.ConnectedOn (G.edgesInside A X) X)
    (hBal : G.BalancedOn (G.edgesInside A X))
    (hcut : (G.boundaryOn A X).card ≤ 3)
    (x₀ x₁ : V) (hx : x₀ ≠ x₁)
    (hport₀ : ∃ e b, G.CrossIncidence A X e b ∧ G.vertex e b = x₀)
    (hport₁ : ∃ e b, G.CrossIncidence A X e b ∧ G.vertex e b = x₁) :
    ∃ p : G.ActualWalk x₀ x₁, p.vertices.Nodup ∧ p.edges.Nodup ∧
      (∀ e ∈ p.edges, e ∈ G.edgesInside A X) ∧
      ∃ v ∈ p.vertices, G.subgraphDegree A v = 2 := by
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
  have hySize : 2 ≤ Y.card := by
    have hSub : ({x₀,x₁} : Finset V) ⊆ Y := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hy₀
      · rcases Finset.mem_singleton.mp hu with rfl
        exact hy₁
    have hSize := Finset.card_le_card hSub
    simpa [hx] using hSize
  have hYConn : G.ConnectedOn (G.edgesInside A Y) Y := by
    let m (w : ↥(↑H : Set (LeftShore X))) : LeftShore Y :=
      ⟨w.val.val,(hY w.val).mpr w.property⟩
    let i : (K.induce (↑H : Set (LeftShore X))) →g
        ((G.underlyingOn (↑(G.edgesInside A Y) : Set E)).induce (↑Y : Set V)) :=
      { toFun := m
        map_rel' := by
          rintro u w ⟨hn,e,he,c,hu,hw⟩
          have huY : G.vertex e c ∈ Y := hu.symm ▸ (m u).property
          have hwY : G.vertex e (!c) ∈ Y := hw.symm ▸ (m w).property
          refine ⟨hn,e,G.mem_edgesInside.mpr ⟨he,?_⟩,c,hu,hw⟩
          cases c
          · exact ⟨huY,hwY⟩
          · exact ⟨hwY,huY⟩ }
    have surj : Function.Surjective i := fun ⟨u,hu⟩ =>
      let z : LeftShore X := ⟨u,hYX hu⟩
      ⟨⟨z,(hY z).mp hu⟩,rfl⟩
    exact (pathHull_connected K (hKC a b)).map i surj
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
    exact G.unique_extra_at_reserved hNA (hRes _ he.2.1) (hA.subcubic _) he.1 hf.1
      (no e c he (Finset.mem_sdiff.mp heD).1) (no f d hf (Finset.mem_sdiff.mp hfD).1)
      rfl (congrArg Subtype.val hsame).symm
  have hYcut := (G.boundaryOn_card_le_of_unique_branches hYX hBr hAtt).trans hcut
  have hBalY : G.BalancedOn (G.edgesInside A Y) := by
    obtain ⟨s,hs,hcomp⟩ := hBal
    refine ⟨s,hs,fun e he => hcomp e ?_⟩
    obtain ⟨heA,heY₀,heY₁⟩ := G.mem_edgesInside.mp he
    exact G.mem_edgesInside.mpr ⟨heA,hYX heY₀,hYX heY₁⟩
  have hYmin (v : V) (hv : v ∈ Y) : 2 ≤ G.subgraphDegree A v :=
    (hRes v hv).trans (G.subgraphDegree_mono hNA v)
  have hcount := G.balanced_shore_boundary_degreeTwo hA Y hySize hYConn hBalY hYmin
  have htwo : (G.degreeTwoIn A Y).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := htwo
  obtain ⟨hwY,hwD⟩ := Finset.mem_filter.mp hw
  let v : LeftShore X := ⟨w,hYX hwY⟩
  obtain ⟨p,hp,hpe,hpY,hvp⟩ := hLift v ((hY v).mp hwY)
  refine ⟨p,hp,hpe,?_ ,w,hvp,hwD⟩
  intro e he
  obtain ⟨heA,heY₀,heY₁⟩ := G.mem_edgesInside.mp (hpY e he)
  exact G.mem_edgesInside.mpr ⟨heA,hYX heY₀,hYX heY₁⟩

end Flow8.SignedGraph
