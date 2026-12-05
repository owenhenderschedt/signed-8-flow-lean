-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.ZMod.Defs
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isAFlow_add
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isAFlow_neg
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isNowhereZero_neg
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every vertex u of G, and
every edge e with e ∈ G.toGraph.edgeSet, assume IsOneEdgeCut (deleteVertex G u) e, witnessed by
nonempty disjoint vertex sets V₁ and V₂ whose union is the vertex set of deleteVertex G u and for
which cutEdges (deleteVertex G u) V₁ V₂ = {e}. Let E₁ and E₂ be edge sets with E₁ ∪ E₂ =
G.toGraph.edgeSet \\ {e} and Disjoint E₁ E₂; for each i = 1, 2, every edge d ∈ Eᵢ has both canonical
directed ends G.source d and G.target d in Vᵢ ∪ {u}.

For i = 1, 2, set Gᵢ = contractEdgeSet G Eᵢ. Assume there is a quotient vertex wᵢ ∈
Gᵢ.toGraph.vertexSet that is the common image identifyEndsMap G Eᵢ x for every x ∈ Vᵢ ∪ {u}, and
assume e ∈ Gᵢ.toGraph.edgeSet ∩ incidentEdges Gᵢ wᵢ. Let aᵢ : β → ZMod 2 and bᵢ : β → ZMod 3, and
write Fᵢ d = (aᵢ d, bᵢ d). Assume IsAFlow Gᵢ Fᵢ, IsNowhereZero Gᵢ Fᵢ, and incidentEdges Gᵢ wᵢ ∩
support aᵢ = ∅ for each i. Assume also that the common-edge values are aligned, a₁ e = a₂ e and b₁ e
= b₂ e; the equality of the ZMod 3 values is the explicit alignment obtained after the permitted
sign adjustment.

Then there is an edge function F : β → ZMod 2 × ZMod 3 such that IsAFlow G F, IsNowhereZero G F, and
incidentEdges G u ∩ support (fun d ↦ (F d).1) = ∅. On the original edge set, F is the piecewise
combination of the two quotient flows: F d = F₂ d for d ∈ E₁, F d = F₁ d for d ∈ E₂, and F e = F₁ e
= F₂ e.
-/
lemma oneEdgeCut_flow_combine {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α) (e : β)
    (he : e ∈ G.toGraph.edgeSet)
    (hcut : IsOneEdgeCut (deleteVertex G u) e)
    (V1 V2 : Set α)
    (hV1_nonempty : V1.Nonempty) (hV2_nonempty : V2.Nonempty)
    (hV_disjoint : Disjoint V1 V2)
    (hV_union : V1 ∪ V2 = (deleteVertex G u).toGraph.vertexSet)
    (hcut_eq : cutEdges (deleteVertex G u) V1 V2 = {e})
    (E1 E2 : Set β)
    (hE_union : E1 ∪ E2 = G.toGraph.edgeSet \ {e})
    (hE_disjoint : Disjoint E1 E2)
    (hE1_ends :
      ∀ d ∈ E1,
        G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u})
    (hE2_ends :
      ∀ d ∈ E2,
        G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u})
    (w1 : (contractEdgeSet G E1).toGraph.vertexSet)
    (w2 : (contractEdgeSet G E2).toGraph.vertexSet)
    (hw1 :
      ∀ x ∈ V1 ∪ {u}, identifyEndsMap G E1 x = w1)
    (hw2 :
      ∀ x ∈ V2 ∪ {u}, identifyEndsMap G E2 x = w2)
    (he1 :
      e ∈ (contractEdgeSet G E1).toGraph.edgeSet ∩
        incidentEdges (contractEdgeSet G E1) w1)
    (he2 :
      e ∈ (contractEdgeSet G E2).toGraph.edgeSet ∩
        incidentEdges (contractEdgeSet G E2) w2)
    (a1 : β → ZMod 2) (b1 : β → ZMod 3)
    (a2 : β → ZMod 2) (b2 : β → ZMod 3)
    (hflow1 :
      IsAFlow (contractEdgeSet G E1) (fun d => (a1 d, b1 d)))
    (hflow2 :
      IsAFlow (contractEdgeSet G E2) (fun d => (a2 d, b2 d)))
    (hnz1 :
      IsNowhereZero (contractEdgeSet G E1) (fun d => (a1 d, b1 d)))
    (hnz2 :
      IsNowhereZero (contractEdgeSet G E2) (fun d => (a2 d, b2 d)))
    (hroot1 :
      incidentEdges (contractEdgeSet G E1) w1 ∩ support a1 = ∅)
    (hroot2 :
      incidentEdges (contractEdgeSet G E2) w2 ∩ support a2 = ∅)
    (h_align_a : a1 e = a2 e) (h_align_b : b1 e = b2 e) :
    ∃ F : β → ZMod 2 × ZMod 3,
      IsAFlow G F ∧
        IsNowhereZero G F ∧
        incidentEdges G u ∩ support (fun d => (F d).1) = ∅ ∧
        (∀ d ∈ E1, F d = (a2 d, b2 d)) ∧
        (∀ d ∈ E2, F d = (a1 d, b1 d)) ∧
        F e = (a1 e, b1 e) ∧
        F e = (a2 e, b2 e) := by
  classical
  let f1 : β → ZMod 2 × ZMod 3 := fun d => (a1 d, b1 d)
  let f2 : β → ZMod 2 × ZMod 3 := fun d => (a2 d, b2 d)
  let F : β → ZMod 2 × ZMod 3 := fun d =>
    if d ∈ E1 then f2 d else f1 d
  have _hcut_guard : IsOneEdgeCut (deleteVertex G u) e := hcut
  have hf1e : f1 e = f2 e := by
    dsimp [f1, f2]
    exact Prod.ext h_align_a h_align_b
  have hE2_not_E1 : ∀ d ∈ E2, d ∉ E1 := by
    intro d hd2 hd1
    exact (Set.disjoint_left.mp hE_disjoint hd1) hd2
  have he_not_E1 : e ∉ E1 := by
    intro he1
    have he_rest : e ∈ G.toGraph.edgeSet \ {e} := by
      rw [← hE_union]
      exact Or.inl he1
    exact he_rest.2 (by simp)
  have he_not_E2 : e ∉ E2 := by
    intro he2
    have he_rest : e ∈ G.toGraph.edgeSet \ {e} := by
      rw [← hE_union]
      exact Or.inr he2
    exact he_rest.2 (by simp)
  have hpart : ∀ d ∈ G.toGraph.edgeSet, d ∈ E1 ∨ d ∈ E2 ∨ d = e := by
    intro d hd
    by_cases hde : d = e
    · exact Or.inr (Or.inr hde)
    have hdrest : d ∈ G.toGraph.edgeSet \ {e} := ⟨hd, by simp [hde]⟩
    have hd12 : d ∈ E1 ∪ E2 := by
      rw [hE_union]
      exact hdrest
    rcases hd12 with hd1 | hd2
    · exact Or.inl hd1
    · exact Or.inr (Or.inl hd2)
  have hdel_vertexSet :
      (deleteVertex G u).toGraph.vertexSet = G.toGraph.vertexSet \ {u} := by
    simp [deleteVertex]
  have hu_not_deleted : u ∉ (deleteVertex G u).toGraph.vertexSet := by
    rw [hdel_vertexSet]
    simp
  have hu_not_V1 : u ∉ V1 := by
    intro hu1
    apply hu_not_deleted
    rw [← hV_union]
    exact Or.inl hu1
  have hu_not_V2 : u ∉ V2 := by
    intro hu2
    apply hu_not_deleted
    rw [← hV_union]
    exact Or.inr hu2
  have he_cut : e ∈ cutEdges (deleteVertex G u) V1 V2 := by
    rw [hcut_eq]
    simp
  have he_cut' :
      ∃ x y, (deleteVertex G u).toGraph.IsLink e x y ∧ x ∈ V1 ∧ y ∈ V2 := by
    simpa [cutEdges] using he_cut
  rcases he_cut' with ⟨x, y, hxy, hx, hy⟩
  have hxyG : G.toGraph.IsLink e x y := by
    exact ((Graph.deleteVerts_isLink G.toGraph ({u} : Set α)).mp hxy).1
  have hxyends :
      (G.source e = x ∧ G.target e = y) ∨
        (G.source e = y ∧ G.target e = x) := by
    exact (G.isLink_source_target e he).eq_and_eq_or_eq_and_eq hxyG
  have hx_not_u : x ≠ u := by
    have hx' := ((Graph.deleteVerts_isLink G.toGraph ({u} : Set α)).mp hxy).2.1
    simpa only [Set.mem_singleton_iff] using hx'
  have hy_not_u : y ≠ u := by
    have hy' := ((Graph.deleteVerts_isLink G.toGraph ({u} : Set α)).mp hxy).2.2
    simpa only [Set.mem_singleton_iff] using hy'
  have he_sides :
      (G.source e ∈ V1 ∧ G.target e ∈ V2) ∨
        (G.source e ∈ V2 ∧ G.target e ∈ V1) := by
    rcases hxyends with h | h
    · left
      constructor
      · rw [h.1]
        exact hx
      · rw [h.2]
        exact hy
    · right
      constructor
      · rw [h.1]
        exact hy
      · rw [h.2]
        exact hx
  have he_not_incident : e ∉ incidentEdges G u := by
    intro heinc
    change ∃ z, G.toGraph.IsLink e u z at heinc
    rcases heinc with ⟨z, huz⟩
    rcases huz.eq_and_eq_or_eq_and_eq hxyG with h | h
    · exact hx_not_u h.1.symm
    · exact hy_not_u h.1.symm
  have he_source_ne_u : G.source e ≠ u := by
    intro hse
    apply he_not_incident
    change ∃ z, G.toGraph.IsLink e u z
    refine ⟨G.target e, ?_⟩
    simpa [hse] using G.isLink_source_target e he
  have he_target_ne_u : G.target e ≠ u := by
    intro hte
    apply he_not_incident
    change ∃ z, G.toGraph.IsLink e u z
    refine ⟨G.source e, ?_⟩
    simpa [hte] using (G.isLink_source_target e he).symm
  have hU_inter : ∀ {z : α}, z ∈ V1 ∪ {u} → z ∈ V2 ∪ {u} → z = u := by
    intro z hz1 hz2
    rcases hz1 with hz1 | hz1
    · rcases hz2 with hz2 | hz2
      · exact False.elim ((Set.disjoint_left.mp hV_disjoint hz1) hz2)
      · simpa using hz2
    · simpa using hz1
  have hU1_closed :
      ∀ s ∈ E1, G.source s ∈ V1 ∪ {u} ↔ G.target s ∈ V1 ∪ {u} := by
    intro s hs
    have hsends := hE1_ends s hs
    exact ⟨fun _ => hsends.2, fun _ => hsends.1⟩
  have hU2_closed :
      ∀ s ∈ E2, G.source s ∈ V2 ∪ {u} ↔ G.target s ∈ V2 ∪ {u} := by
    intro s hs
    have hsends := hE2_ends s hs
    exact ⟨fun _ => hsends.2, fun _ => hsends.1⟩
  have hU1_nonempty : (V1 ∪ {u}).Nonempty := by
    rcases hV1_nonempty with ⟨v, hv⟩
    exact ⟨v, Or.inl hv⟩
  have hU2_nonempty : (V2 ∪ {u}).Nonempty := by
    rcases hV2_nonempty with ⟨v, hv⟩
    exact ⟨v, Or.inl hv⟩
  have hout1 :
      outStar (contractEdgeSet G E1) w1.1 =
        {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.source d ∈ V1 ∪ {u}} := by
    simpa using
      (contractEdgeSet_outStar_eq_of_fiber G E1 (V1 ∪ {u}) w1.1
        hU1_nonempty hU1_closed hw1)
  have hin1 :
      inStar (contractEdgeSet G E1) w1.1 =
        {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.target d ∈ V1 ∪ {u}} := by
    simpa using
      (contractEdgeSet_inStar_eq_of_fiber G E1 (V1 ∪ {u}) w1.1
        hU1_nonempty hU1_closed hw1)
  have hout2 :
      outStar (contractEdgeSet G E2) w2.1 =
        {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.source d ∈ V2 ∪ {u}} := by
    simpa using
      (contractEdgeSet_outStar_eq_of_fiber G E2 (V2 ∪ {u}) w2.1
        hU2_nonempty hU2_closed hw2)
  have hin2 :
      inStar (contractEdgeSet G E2) w2.1 =
        {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.target d ∈ V2 ∪ {u}} := by
    simpa using
      (contractEdgeSet_inStar_eq_of_fiber G E2 (V2 ∪ {u}) w2.1
        hU2_nonempty hU2_closed hw2)
  have sum_set_congr
      (f g : β → ZMod 2 × ZMod 3) (s t : Set β) (hs : s.Finite) (ht : t.Finite)
      (hst : s = t) (hfg : ∀ d ∈ t, f d = g d) :
      Finset.sum hs.toFinset f = Finset.sum ht.toFinset g := by
    subst s
    have hfin : hs.toFinset = ht.toFinset := by
      ext d
      simp
    rw [hfin]
    exact Finset.sum_congr rfl (fun d hd => hfg d (by simpa using hd))
  have sum_union_eq
      (f : β → ZMod 2 × ZMod 3) (s t : Set β) (hs : s.Finite) (ht : t.Finite)
      (hdis : Disjoint s t) :
      Finset.sum hs.toFinset f + Finset.sum ht.toFinset f =
        Finset.sum (hs.union ht).toFinset f := by
    have hdis' : Disjoint hs.toFinset ht.toFinset :=
      (Set.Finite.disjoint_toFinset).2 hdis
    calc
      Finset.sum hs.toFinset f + Finset.sum ht.toFinset f =
          Finset.sum (hs.toFinset ∪ ht.toFinset) f := by
            symm
            exact Finset.sum_union hdis'
      _ = Finset.sum (hs.union ht).toFinset f := by
        rw [Set.Finite.toFinset_union]
  have hside1 :
      ∀ v ∈ V1,
        outStar (contractEdgeSet G E2) (identifyEndsMap G E2 v) =
            outStar G v ∧
        inStar (contractEdgeSet G E2) (identifyEndsMap G E2 v) =
            inStar G v ∧
        (∀ d ∈ outStar G v, F d = f2 d) ∧
        (∀ d ∈ inStar G v, F d = f2 d) := by
    intro v hv1
    have hv_not_V2 : v ∉ V2 := Set.disjoint_left.mp hV_disjoint hv1
    have hv_ne_u : v ≠ u := by
      intro hvu
      apply hu_not_V1
      rw [← hvu]
      exact hv1
    have hv_not_U2 : v ∉ V2 ∪ {u} := by
      intro hv
      rcases hv with hv | hv
      · exact hv_not_V2 hv
      · exact hv_ne_u (by simpa using hv)
    have hclosed :
        ∀ s ∈ E2, G.source s ∈ ({v} : Set α) ↔
          G.target s ∈ ({v} : Set α) := by
      intro s hs
      have hsends := hE2_ends s hs
      have hsource : G.source s ∉ ({v} : Set α) := by
        intro hsv
        apply hv_not_U2
        have hsv' : G.source s = v := by simpa using hsv
        rw [← hsv']
        exact hsends.1
      have htarget : G.target s ∉ ({v} : Set α) := by
        intro htv
        apply hv_not_U2
        have htv' : G.target s = v := by simpa using htv
        rw [← htv']
        exact hsends.2
      exact ⟨fun h => (hsource h).elim, fun h => (htarget h).elim⟩
    have hw :
        ∀ x ∈ ({v} : Set α), identifyEndsMap G E2 x =
          identifyEndsMap G E2 v := by
      intro x hx
      have hxv : x = v := by simpa using hx
      rw [hxv]
    have hout_raw :=
      contractEdgeSet_outStar_eq_of_fiber G E2 ({v} : Set α)
        (identifyEndsMap G E2 v) (by exact ⟨v, by simp⟩) hclosed hw
    have hin_raw :=
      contractEdgeSet_inStar_eq_of_fiber G E2 ({v} : Set α)
        (identifyEndsMap G E2 v) (by exact ⟨v, by simp⟩) hclosed hw
    have hnoE2_out : ∀ d ∈ outStar G v, d ∉ E2 := by
      intro d hd hd2
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
      apply hv_not_U2
      rw [← hd'.2]
      exact (hE2_ends d hd2).1
    have hnoE2_in : ∀ d ∈ inStar G v, d ∉ E2 := by
      intro d hd hd2
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
      apply hv_not_U2
      rw [← hd'.2]
      exact (hE2_ends d hd2).2
    have hout_eq :
        outStar (contractEdgeSet G E2) (identifyEndsMap G E2 v) =
          outStar G v := by
      rw [hout_raw]
      ext d
      constructor
      · intro hd
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.source d ∈ ({v} : Set α) at hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = v
        exact ⟨hd.1, by simpa using hd.2.2⟩
      · intro hd
        have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.source d ∈ ({v} : Set α)
        exact ⟨hd'.1, hnoE2_out d hd, by simpa using hd'.2⟩
    have hin_eq :
        inStar (contractEdgeSet G E2) (identifyEndsMap G E2 v) =
          inStar G v := by
      rw [hin_raw]
      ext d
      constructor
      · intro hd
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.target d ∈ ({v} : Set α) at hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = v
        exact ⟨hd.1, by simpa using hd.2.2⟩
      · intro hd
        have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.target d ∈ ({v} : Set α)
        exact ⟨hd'.1, hnoE2_in d hd, by simpa using hd'.2⟩
    have hF2_out : ∀ d ∈ outStar G v, F d = f2 d := by
      intro d hd
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
      rcases hpart d hd'.1 with hd1 | hd2 | hde
      · simp [F, hd1]
      · exact (hnoE2_out d hd hd2).elim
      · subst d
        simp [F, he_not_E1, hf1e]
    have hF2_in : ∀ d ∈ inStar G v, F d = f2 d := by
      intro d hd
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
      rcases hpart d hd'.1 with hd1 | hd2 | hde
      · simp [F, hd1]
      · exact (hnoE2_in d hd hd2).elim
      · subst d
        simp [F, he_not_E1, hf1e]
    exact ⟨hout_eq, hin_eq, hF2_out, hF2_in⟩
  have hside2 :
      ∀ v ∈ V2,
        outStar (contractEdgeSet G E1) (identifyEndsMap G E1 v) =
            outStar G v ∧
        inStar (contractEdgeSet G E1) (identifyEndsMap G E1 v) =
            inStar G v ∧
        (∀ d ∈ outStar G v, F d = f1 d) ∧
        (∀ d ∈ inStar G v, F d = f1 d) := by
    intro v hv2
    have hv_not_V1 : v ∉ V1 := by
      intro hv1
      exact (Set.disjoint_left.mp hV_disjoint hv1) hv2
    have hv_ne_u : v ≠ u := by
      intro hvu
      apply hu_not_V2
      rw [← hvu]
      exact hv2
    have hv_not_U1 : v ∉ V1 ∪ {u} := by
      intro hv
      rcases hv with hv | hv
      · exact hv_not_V1 hv
      · exact hv_ne_u (by simpa using hv)
    have hclosed :
        ∀ s ∈ E1, G.source s ∈ ({v} : Set α) ↔
          G.target s ∈ ({v} : Set α) := by
      intro s hs
      have hsends := hE1_ends s hs
      have hsource : G.source s ∉ ({v} : Set α) := by
        intro hsv
        apply hv_not_U1
        have hsv' : G.source s = v := by simpa using hsv
        rw [← hsv']
        exact hsends.1
      have htarget : G.target s ∉ ({v} : Set α) := by
        intro htv
        apply hv_not_U1
        have htv' : G.target s = v := by simpa using htv
        rw [← htv']
        exact hsends.2
      exact ⟨fun h => (hsource h).elim, fun h => (htarget h).elim⟩
    have hw :
        ∀ x ∈ ({v} : Set α), identifyEndsMap G E1 x =
          identifyEndsMap G E1 v := by
      intro x hx
      have hxv : x = v := by simpa using hx
      rw [hxv]
    have hout_raw :=
      contractEdgeSet_outStar_eq_of_fiber G E1 ({v} : Set α)
        (identifyEndsMap G E1 v) (by exact ⟨v, by simp⟩) hclosed hw
    have hin_raw :=
      contractEdgeSet_inStar_eq_of_fiber G E1 ({v} : Set α)
        (identifyEndsMap G E1 v) (by exact ⟨v, by simp⟩) hclosed hw
    have hnoE1_out : ∀ d ∈ outStar G v, d ∉ E1 := by
      intro d hd hd1
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
      apply hv_not_U1
      rw [← hd'.2]
      exact (hE1_ends d hd1).1
    have hnoE1_in : ∀ d ∈ inStar G v, d ∉ E1 := by
      intro d hd hd1
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
      apply hv_not_U1
      rw [← hd'.2]
      exact (hE1_ends d hd1).2
    have hout_eq :
        outStar (contractEdgeSet G E1) (identifyEndsMap G E1 v) =
          outStar G v := by
      rw [hout_raw]
      ext d
      constructor
      · intro hd
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.source d ∈ ({v} : Set α) at hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = v
        exact ⟨hd.1, by simpa using hd.2.2⟩
      · intro hd
        have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.source d ∈ ({v} : Set α)
        exact ⟨hd'.1, hnoE1_out d hd, by simpa using hd'.2⟩
    have hin_eq :
        inStar (contractEdgeSet G E1) (identifyEndsMap G E1 v) =
          inStar G v := by
      rw [hin_raw]
      ext d
      constructor
      · intro hd
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.target d ∈ ({v} : Set α) at hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = v
        exact ⟨hd.1, by simpa using hd.2.2⟩
      · intro hd
        have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.target d ∈ ({v} : Set α)
        exact ⟨hd'.1, hnoE1_in d hd, by simpa using hd'.2⟩
    have hF1_out : ∀ d ∈ outStar G v, F d = f1 d := by
      intro d hd
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
      simp [F, hnoE1_out d hd]
    have hF1_in : ∀ d ∈ inStar G v, F d = f1 d := by
      intro d hd
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
      simp [F, hnoE1_in d hd]
    exact ⟨hout_eq, hin_eq, hF1_out, hF1_in⟩
  have hE1_not_E2 : ∀ d ∈ E1, d ∉ E2 := by
    intro d hd1 hd2
    exact (Set.disjoint_left.mp hE_disjoint hd1) hd2
  let P1out : Set β :=
    {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.source d ∈ V1 ∪ {u}}
  let P1in : Set β :=
    {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.target d ∈ V1 ∪ {u}}
  let P2out : Set β :=
    {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.source d ∈ V2 ∪ {u}}
  let P2in : Set β :=
    {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.target d ∈ V2 ∪ {u}}
  have hP1out : outStar (contractEdgeSet G E1) w1.1 = P1out := by
    simpa [P1out] using hout1
  have hP1in : inStar (contractEdgeSet G E1) w1.1 = P1in := by
    simpa [P1in] using hin1
  have hP2out : outStar (contractEdgeSet G E2) w2.1 = P2out := by
    simpa [P2out] using hout2
  have hP2in : inStar (contractEdgeSet G E2) w2.1 = P2in := by
    simpa [P2in] using hin2
  have hF1_P1out : ∀ d ∈ P1out, F d = f1 d := by
    intro d hd
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.source d ∈ V1 ∪ {u} at hd
    simp [F, hd.2.1]
  have hF1_P1in : ∀ d ∈ P1in, F d = f1 d := by
    intro d hd
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.target d ∈ V1 ∪ {u} at hd
    simp [F, hd.2.1]
  have hF2_P2out : ∀ d ∈ P2out, F d = f2 d := by
    intro d hd
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.source d ∈ V2 ∪ {u} at hd
    by_cases hd1 : d ∈ E1
    · simp [F, hd1]
    · rcases hpart d hd.1 with hd1' | hd2 | hde
      · exact (hd1 hd1').elim
      · exact (hd.2.1 hd2).elim
      · subst d
        simp [F, he_not_E1, hf1e]
  have hF2_P2in : ∀ d ∈ P2in, F d = f2 d := by
    intro d hd
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.target d ∈ V2 ∪ {u} at hd
    by_cases hd1 : d ∈ E1
    · simp [F, hd1]
    · rcases hpart d hd.1 with hd1' | hd2 | hde
      · exact (hd1 hd1').elim
      · exact (hd.2.1 hd2).elim
      · subst d
        simp [F, he_not_E1, hf1e]
  have hPout_disjoint : Disjoint P1out P2out := by
    rw [Set.disjoint_left]
    intro d hd1 hd2
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.source d ∈ V1 ∪ {u} at hd1
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.source d ∈ V2 ∪ {u} at hd2
    rcases hpart d hd1.1 with hdE1 | hdE2 | hde
    · exact (hd1.2.1 hdE1).elim
    · exact (hd2.2.1 hdE2).elim
    · have hsu : G.source e = u := by
        apply hU_inter
        · simpa [hde] using hd1.2.2
        · simpa [hde] using hd2.2.2
      exact he_source_ne_u hsu
  have hPin_disjoint : Disjoint P1in P2in := by
    rw [Set.disjoint_left]
    intro d hd1 hd2
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.target d ∈ V1 ∪ {u} at hd1
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.target d ∈ V2 ∪ {u} at hd2
    rcases hpart d hd1.1 with hdE1 | hdE2 | hde
    · exact (hd1.2.1 hdE1).elim
    · exact (hd2.2.1 hdE2).elim
    · have htu : G.target e = u := by
        apply hU_inter
        · simpa [hde] using hd1.2.2
        · simpa [hde] using hd2.2.2
      exact he_target_ne_u htu
  have hPout_union : P1out ∪ P2out = outStar G u ∪ {e} := by
    ext d
    constructor
    · intro hd
      rcases hd with hd | hd
      · change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.source d ∈ V1 ∪ {u} at hd
        rcases hpart d hd.1 with hdE1 | hdE2 | hde
        · exact (hd.2.1 hdE1).elim
        · left
          change d ∈ G.toGraph.edgeSet ∧ G.source d = u
          exact ⟨hd.1, hU_inter hd.2.2 (hE2_ends d hdE2).1⟩
        · right
          simp [hde]
      · change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.source d ∈ V2 ∪ {u} at hd
        rcases hpart d hd.1 with hdE1 | hdE2 | hde
        · left
          change d ∈ G.toGraph.edgeSet ∧ G.source d = u
          exact ⟨hd.1, hU_inter (hE1_ends d hdE1).1 hd.2.2⟩
        · exact (hd.2.1 hdE2).elim
        · right
          simp [hde]
    · intro hd
      rcases hd with hd | hd
      · have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = u at hd'
        rcases hpart d hd'.1 with hdE1 | hdE2 | hde
        · right
          change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
            G.source d ∈ V2 ∪ {u}
          exact ⟨hd'.1, hE1_not_E2 d hdE1,
            Or.inr (by simpa using hd'.2)⟩
        · left
          change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
            G.source d ∈ V1 ∪ {u}
          exact ⟨hd'.1, hE2_not_E1 d hdE2,
            Or.inr (by simpa using hd'.2)⟩
        · exact (he_source_ne_u (by simpa [hde] using hd'.2)).elim
      · have hde : d = e := by simpa using hd
        subst d
        rcases he_sides with hs | hs
        · left
          change e ∈ G.toGraph.edgeSet ∧ e ∉ E1 ∧
            G.source e ∈ V1 ∪ {u}
          exact ⟨he, he_not_E1, Or.inl hs.1⟩
        · right
          change e ∈ G.toGraph.edgeSet ∧ e ∉ E2 ∧
            G.source e ∈ V2 ∪ {u}
          exact ⟨he, he_not_E2, Or.inl hs.1⟩
  have hPin_union : P1in ∪ P2in = inStar G u ∪ {e} := by
    ext d
    constructor
    · intro hd
      rcases hd with hd | hd
      · change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.target d ∈ V1 ∪ {u} at hd
        rcases hpart d hd.1 with hdE1 | hdE2 | hde
        · exact (hd.2.1 hdE1).elim
        · left
          change d ∈ G.toGraph.edgeSet ∧ G.target d = u
          exact ⟨hd.1, hU_inter hd.2.2 (hE2_ends d hdE2).2⟩
        · right
          simp [hde]
      · change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.target d ∈ V2 ∪ {u} at hd
        rcases hpart d hd.1 with hdE1 | hdE2 | hde
        · left
          change d ∈ G.toGraph.edgeSet ∧ G.target d = u
          exact ⟨hd.1, hU_inter (hE1_ends d hdE1).2 hd.2.2⟩
        · exact (hd.2.1 hdE2).elim
        · right
          simp [hde]
    · intro hd
      rcases hd with hd | hd
      · have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = u at hd'
        rcases hpart d hd'.1 with hdE1 | hdE2 | hde
        · right
          change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
            G.target d ∈ V2 ∪ {u}
          exact ⟨hd'.1, hE1_not_E2 d hdE1,
            Or.inr (by simpa using hd'.2)⟩
        · left
          change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
            G.target d ∈ V1 ∪ {u}
          exact ⟨hd'.1, hE2_not_E1 d hdE2,
            Or.inr (by simpa using hd'.2)⟩
        · exact (he_target_ne_u (by simpa [hde] using hd'.2)).elim
      · have hde : d = e := by simpa using hd
        subst d
        rcases he_sides with hs | hs
        · right
          change e ∈ G.toGraph.edgeSet ∧ e ∉ E2 ∧
            G.target e ∈ V2 ∪ {u}
          exact ⟨he, he_not_E2, Or.inl hs.2⟩
        · left
          change e ∈ G.toGraph.edgeSet ∧ e ∉ E1 ∧
            G.target e ∈ V1 ∪ {u}
          exact ⟨he, he_not_E1, Or.inl hs.2⟩
  have hP1out_finite : P1out.Finite := by
    rw [← hP1out]
    exact finite_outStar (contractEdgeSet G E1) w1.1
  have hP1in_finite : P1in.Finite := by
    rw [← hP1in]
    exact finite_inStar (contractEdgeSet G E1) w1.1
  have hP2out_finite : P2out.Finite := by
    rw [← hP2out]
    exact finite_outStar (contractEdgeSet G E2) w2.1
  have hP2in_finite : P2in.Finite := by
    rw [← hP2in]
    exact finite_inStar (contractEdgeSet G E2) w2.1
  have hroot1_out :
      Finset.sum (Set.Finite.toFinset
          (finite_outStar (contractEdgeSet G E1) w1.1)) f1 =
        Finset.sum hP1out_finite.toFinset F := by
    exact sum_set_congr f1 F
      (outStar (contractEdgeSet G E1) w1.1) P1out
      (finite_outStar (contractEdgeSet G E1) w1.1) hP1out_finite
      hP1out (fun d hd => (hF1_P1out d hd).symm)
  have hroot1_in :
      Finset.sum (Set.Finite.toFinset
          (finite_inStar (contractEdgeSet G E1) w1.1)) f1 =
        Finset.sum hP1in_finite.toFinset F := by
    exact sum_set_congr f1 F
      (inStar (contractEdgeSet G E1) w1.1) P1in
      (finite_inStar (contractEdgeSet G E1) w1.1) hP1in_finite
      hP1in (fun d hd => (hF1_P1in d hd).symm)
  have hroot2_out :
      Finset.sum (Set.Finite.toFinset
          (finite_outStar (contractEdgeSet G E2) w2.1)) f2 =
        Finset.sum hP2out_finite.toFinset F := by
    exact sum_set_congr f2 F
      (outStar (contractEdgeSet G E2) w2.1) P2out
      (finite_outStar (contractEdgeSet G E2) w2.1) hP2out_finite
      hP2out (fun d hd => (hF2_P2out d hd).symm)
  have hroot2_in :
      Finset.sum (Set.Finite.toFinset
          (finite_inStar (contractEdgeSet G E2) w2.1)) f2 =
        Finset.sum hP2in_finite.toFinset F := by
    exact sum_set_congr f2 F
      (inStar (contractEdgeSet G E2) w2.1) P2in
      (finite_inStar (contractEdgeSet G E2) w2.1) hP2in_finite
      hP2in (fun d hd => (hF2_P2in d hd).symm)
  have hsingleton_finite : ({e} : Set β).Finite := Set.finite_singleton e
  have hsingleton_finset : hsingleton_finite.toFinset = {e} := by
    ext d
    simp
  have hout_single_disjoint : Disjoint (outStar G u) ({e} : Set β) := by
    rw [Set.disjoint_singleton_right]
    intro heout
    have heout' := heout
    change e ∈ G.toGraph.edgeSet ∧ G.source e = u at heout'
    exact he_source_ne_u heout'.2
  have hin_single_disjoint : Disjoint (inStar G u) ({e} : Set β) := by
    rw [Set.disjoint_singleton_right]
    intro hein
    have hein' := hein
    change e ∈ G.toGraph.edgeSet ∧ G.target e = u at hein'
    exact he_target_ne_u hein'.2
  have hfin_out_union :
      (hP1out_finite.union hP2out_finite).toFinset =
        ((finite_outStar G u).union hsingleton_finite).toFinset := by
    ext d
    simp only [Set.Finite.mem_toFinset]
    rw [hPout_union]
  have hfin_in_union :
      (hP1in_finite.union hP2in_finite).toFinset =
        ((finite_inStar G u).union hsingleton_finite).toFinset := by
    ext d
    simp only [Set.Finite.mem_toFinset]
    rw [hPin_union]
  have hsum_out_single :
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
        Finset.sum ((finite_outStar G u).union hsingleton_finite).toFinset F := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
          Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F +
            Finset.sum hsingleton_finite.toFinset F := by
              rw [hsingleton_finset]
              simp
      _ = Finset.sum ((finite_outStar G u).union hsingleton_finite).toFinset F :=
        sum_union_eq F (outStar G u) ({e} : Set β)
          (finite_outStar G u) hsingleton_finite hout_single_disjoint
  have hsum_in_single :
      Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e =
        Finset.sum ((finite_inStar G u).union hsingleton_finite).toFinset F := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e =
          Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F +
            Finset.sum hsingleton_finite.toFinset F := by
              rw [hsingleton_finset]
              simp
      _ = Finset.sum ((finite_inStar G u).union hsingleton_finite).toFinset F :=
        sum_union_eq F (inStar G u) ({e} : Set β)
          (finite_inStar G u) hsingleton_finite hin_single_disjoint
  have hsum_out_decomp :
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
        Finset.sum hP1out_finite.toFinset F +
          Finset.sum hP2out_finite.toFinset F := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
          Finset.sum ((finite_outStar G u).union hsingleton_finite).toFinset F :=
            hsum_out_single
      _ = Finset.sum (hP1out_finite.union hP2out_finite).toFinset F := by
            rw [hfin_out_union]
      _ = Finset.sum hP1out_finite.toFinset F +
            Finset.sum hP2out_finite.toFinset F :=
          (sum_union_eq F P1out P2out hP1out_finite hP2out_finite
            hPout_disjoint).symm
  have hsum_in_decomp :
      Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e =
        Finset.sum hP1in_finite.toFinset F +
          Finset.sum hP2in_finite.toFinset F := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e =
          Finset.sum ((finite_inStar G u).union hsingleton_finite).toFinset F :=
            hsum_in_single
      _ = Finset.sum (hP1in_finite.union hP2in_finite).toFinset F := by
            rw [hfin_in_union]
      _ = Finset.sum hP1in_finite.toFinset F +
            Finset.sum hP2in_finite.toFinset F :=
          (sum_union_eq F P1in P2in hP1in_finite hP2in_finite
            hPin_disjoint).symm
  have hcons_v1 :
      ∀ v ∈ V1,
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) F =
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) F := by
    intro v hv
    rcases hside1 v hv with ⟨hout, hin, hFout, hFin⟩
    have hflowv :
        Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E2)
              (identifyEndsMap G E2 v))) f2 =
          Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E2)
              (identifyEndsMap G E2 v))) f2 := by
      simpa [f2] using hflow2 (identifyEndsMap G E2 v)
    have hout_sum :
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) F =
          Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E2)
              (identifyEndsMap G E2 v))) f2 := by
      exact sum_set_congr F f2 (outStar G v)
        (outStar (contractEdgeSet G E2) (identifyEndsMap G E2 v))
        (finite_outStar G v)
        (finite_outStar (contractEdgeSet G E2)
          (identifyEndsMap G E2 v)) hout.symm
        (fun d hd => hFout d (by rw [hout] at hd; exact hd))
    have hin_sum :
        Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E2)
              (identifyEndsMap G E2 v))) f2 =
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) F := by
      exact sum_set_congr f2 F
        (inStar (contractEdgeSet G E2) (identifyEndsMap G E2 v))
        (inStar G v)
        (finite_inStar (contractEdgeSet G E2)
          (identifyEndsMap G E2 v)) (finite_inStar G v) hin
        (fun d hd => (hFin d hd).symm)
    exact hout_sum.trans (hflowv.trans hin_sum)
  have hcons_v2 :
      ∀ v ∈ V2,
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) F =
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) F := by
    intro v hv
    rcases hside2 v hv with ⟨hout, hin, hFout, hFin⟩
    have hflowv :
        Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E1)
              (identifyEndsMap G E1 v))) f1 =
          Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E1)
              (identifyEndsMap G E1 v))) f1 := by
      simpa [f1] using hflow1 (identifyEndsMap G E1 v)
    have hout_sum :
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) F =
          Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E1)
              (identifyEndsMap G E1 v))) f1 := by
      exact sum_set_congr F f1 (outStar G v)
        (outStar (contractEdgeSet G E1) (identifyEndsMap G E1 v))
        (finite_outStar G v)
        (finite_outStar (contractEdgeSet G E1)
          (identifyEndsMap G E1 v)) hout.symm
        (fun d hd => hFout d (by rw [hout] at hd; exact hd))
    have hin_sum :
        Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E1)
              (identifyEndsMap G E1 v))) f1 =
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) F := by
      exact sum_set_congr f1 F
        (inStar (contractEdgeSet G E1) (identifyEndsMap G E1 v))
        (inStar G v)
        (finite_inStar (contractEdgeSet G E1)
          (identifyEndsMap G E1 v)) (finite_inStar G v) hin
        (fun d hd => (hFin d hd).symm)
    exact hout_sum.trans (hflowv.trans hin_sum)
  have hcons_u :
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F =
        Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F := by
    have hflow1u :
        Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E1) w1.1)) f1 =
          Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E1) w1.1)) f1 := by
      simpa [f1] using hflow1 w1.1
    have hflow2u :
        Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E2) w2.1)) f2 =
          Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E2) w2.1)) f2 := by
      simpa [f2] using hflow2 w2.1
    have h1 :
        Finset.sum hP1out_finite.toFinset F =
          Finset.sum hP1in_finite.toFinset F := by
      exact hroot1_out.symm.trans (hflow1u.trans hroot1_in)
    have h2 :
        Finset.sum hP2out_finite.toFinset F =
          Finset.sum hP2in_finite.toFinset F := by
      exact hroot2_out.symm.trans (hflow2u.trans hroot2_in)
    have hadd := congrArg₂ (fun x y => x + y) h1 h2
    have hcancel :
        Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
          Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e := by
      calc
        Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
            Finset.sum hP1out_finite.toFinset F +
              Finset.sum hP2out_finite.toFinset F := hsum_out_decomp
        _ = Finset.sum hP1in_finite.toFinset F +
              Finset.sum hP2in_finite.toFinset F := hadd
        _ = Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e :=
          hsum_in_decomp.symm
    exact add_right_cancel hcancel
  have hflowF : IsAFlow G F := by
    unfold IsAFlow
    intro v
    by_cases hvG : v ∈ G.toGraph.vertexSet
    · by_cases hvu : v = u
      · subst v
        exact hcons_u
      · have hvdel : v ∈ (deleteVertex G u).toGraph.vertexSet := by
          rw [hdel_vertexSet]
          exact ⟨hvG, by simpa using hvu⟩
        have hvside : v ∈ V1 ∪ V2 := by
          rw [hV_union]
          exact hvdel
        rcases hvside with hv1 | hv2
        · exact hcons_v1 v hv1
        · exact hcons_v2 v hv2
    · have hout_empty : outStar G v = ∅ := by
        ext d
        constructor
        · intro hd
          have hd' := hd
          change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
          exfalso
          apply hvG
          have hmem := (G.isLink_source_target d hd'.1).left_mem
          rw [hd'.2] at hmem
          exact hmem
        · intro hd
          simp at hd
      have hin_empty : inStar G v = ∅ := by
        ext d
        constructor
        · intro hd
          have hd' := hd
          change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
          exfalso
          apply hvG
          have hmem := (G.isLink_source_target d hd'.1).right_mem
          rw [hd'.2] at hmem
          exact hmem
        · intro hd
          simp at hd
      have hout_fin_empty :
          (finite_outStar G v).toFinset = ∅ := by
        ext d
        simp [hout_empty]
      have hin_fin_empty :
          (finite_inStar G v).toFinset = ∅ := by
        ext d
        simp [hin_empty]
      rw [hout_fin_empty, hin_fin_empty]
  have hF_E1 : ∀ d ∈ E1, F d = f2 d := by
    intro d hd
    simp [F, hd]
  have hF_E2 : ∀ d ∈ E2, F d = f1 d := by
    intro d hd
    simp [F, hE2_not_E1 d hd]
  have hF_e1 : F e = f1 e := by
    simp [F, he_not_E1]
  have hF_e2 : F e = f2 e := hF_e1.trans hf1e
  have hnzF : IsNowhereZero G F := by
    unfold IsNowhereZero at hnz1 hnz2 ⊢
    intro hz
    rcases hz with ⟨d, hdG, hdz⟩
    rcases hpart d hdG with hd1 | hd2 | hde
    · apply hnz2
      refine ⟨d,
        (contractEdgeSet_edge_mem_iff G E2 d).2
          ⟨hdG, hE1_not_E2 d hd1⟩, ?_⟩
      exact (hF_E1 d hd1).symm.trans hdz
    · apply hnz1
      refine ⟨d,
        (contractEdgeSet_edge_mem_iff G E1 d).2
          ⟨hdG, hE2_not_E1 d hd2⟩, ?_⟩
      exact (hF_E2 d hd2).symm.trans hdz
    · subst d
      have hbad1 : False := hnz1 ⟨e, he1.1, hF_e1.symm.trans hdz⟩
      have _hbad2 : False := hnz2 ⟨e, he2.1, hF_e2.symm.trans hdz⟩
      exact hbad1
  have hrootF :
      incidentEdges G u ∩ support (fun d => (F d).1) = ∅ := by
    ext d
    constructor
    · intro hd
      rcases hd with ⟨hdinc, hdsupp⟩
      have hdG : d ∈ G.toGraph.edgeSet := by
        have hdinc' := hdinc
        change ∃ z, G.toGraph.IsLink d u z at hdinc'
        rcases hdinc' with ⟨z, hlink⟩
        exact hlink.edge_mem
      rcases hpart d hdG with hd1 | hd2 | hde
      · have hsa2 : d ∈ support a2 := by
          change (F d).1 ≠ 0 at hdsupp
          change a2 d ≠ 0
          rw [hF_E1 d hd1] at hdsupp
          simpa [f2] using hdsupp
        have hlink2 :
            (contractEdgeSet G E2).toGraph.IsLink d
              (identifyEndsMap G E2 (G.source d))
              (identifyEndsMap G E2 (G.target d)) :=
          contractEdgeSet_isLink_of_mem G E2 d
            ⟨hdG, hE1_not_E2 d hd1⟩
        have hq2u : identifyEndsMap G E2 u = w2.1 :=
          hw2 u (by simp)
        have hdinc' := hdinc
        change ∃ z, G.toGraph.IsLink d u z at hdinc'
        rcases hdinc' with ⟨z, huz⟩
        have hlinkd := G.isLink_source_target d hdG
        have hinc2 :
            d ∈ incidentEdges (contractEdgeSet G E2) w2.1 := by
          change ∃ z, (contractEdgeSet G E2).toGraph.IsLink d w2.1 z
          rcases huz.eq_and_eq_or_eq_and_eq hlinkd with h | h
          · refine ⟨identifyEndsMap G E2 (G.target d), ?_⟩
            have hs : identifyEndsMap G E2 (G.source d) = w2.1 := by
              rw [← h.1]
              exact hq2u
            simpa [hs] using hlink2
          · refine ⟨identifyEndsMap G E2 (G.source d), ?_⟩
            have ht : identifyEndsMap G E2 (G.target d) = w2.1 := by
              rw [← h.1]
              exact hq2u
            simpa [ht] using hlink2.symm
        have hbad :
            d ∈ incidentEdges (contractEdgeSet G E2) w2.1 ∩
              support a2 := ⟨hinc2, hsa2⟩
        rw [hroot2] at hbad
        exact hbad
      · have hsa1 : d ∈ support a1 := by
          change (F d).1 ≠ 0 at hdsupp
          change a1 d ≠ 0
          rw [hF_E2 d hd2] at hdsupp
          simpa [f1] using hdsupp
        have hlink1 :
            (contractEdgeSet G E1).toGraph.IsLink d
              (identifyEndsMap G E1 (G.source d))
              (identifyEndsMap G E1 (G.target d)) :=
          contractEdgeSet_isLink_of_mem G E1 d
            ⟨hdG, hE2_not_E1 d hd2⟩
        have hq1u : identifyEndsMap G E1 u = w1.1 :=
          hw1 u (by simp)
        have hdinc' := hdinc
        change ∃ z, G.toGraph.IsLink d u z at hdinc'
        rcases hdinc' with ⟨z, huz⟩
        have hlinkd := G.isLink_source_target d hdG
        have hinc1 :
            d ∈ incidentEdges (contractEdgeSet G E1) w1.1 := by
          change ∃ z, (contractEdgeSet G E1).toGraph.IsLink d w1.1 z
          rcases huz.eq_and_eq_or_eq_and_eq hlinkd with h | h
          · refine ⟨identifyEndsMap G E1 (G.target d), ?_⟩
            have hs : identifyEndsMap G E1 (G.source d) = w1.1 := by
              rw [← h.1]
              exact hq1u
            simpa [hs] using hlink1
          · refine ⟨identifyEndsMap G E1 (G.source d), ?_⟩
            have ht : identifyEndsMap G E1 (G.target d) = w1.1 := by
              rw [← h.1]
              exact hq1u
            simpa [ht] using hlink1.symm
        have hbad :
            d ∈ incidentEdges (contractEdgeSet G E1) w1.1 ∩
              support a1 := ⟨hinc1, hsa1⟩
        rw [hroot1] at hbad
        exact hbad
      · subst d
        exact (he_not_incident hdinc).elim
    · intro hd
      simp at hd
  refine ⟨F, hflowF, hnzF, hrootF, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp [F, f2, hd]
  · intro d hd
    simp [F, f1, hE2_not_E1 d hd]
  · simpa [f1] using hF_e1
  · simpa [f2] using hF_e2
