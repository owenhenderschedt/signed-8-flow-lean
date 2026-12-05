import Flow8.DevosSeed.LLZSignedRim
import Flow8.DevosSeed.ClaimNineTrace

/-! Incidence bookkeeping for the original core and the final signed
quotient. Degree outside the prescribed positive minor is counted
by the original negative incidences of the pre-contracted graph. -/
namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.DevosSeed.LinkageObstruction
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem sum_subgraphDegree_filter_fibre {W : Type*} [DecidableEq W]
    (G : SignedGraph V E) (C : Finset E) (f : V → W) (w : W) :
    (∑ v ∈ Finset.univ.filter (fun v => f v = w), G.subgraphDegree C v) =
      ((C.product (Finset.univ : Finset Bool)).filter (fun a => f (G.atVertex a) = w)).card := by
  classical
  simp only [subgraphDegree,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

namespace PositiveBridgeReduction

variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)

theorem posEdges_degree (v : ↥Q.core) :
    Q.quotient.subgraphDegree Q.PosEdges v = G.subgraphDegree (G.positiveCycleCore A) v.val := by
  classical
  unfold subgraphDegree
  apply Finset.card_bij (fun (a : Incidence ↥(G.bridgeRetained A)) _ => (a.1.val.val,a.2))
  · rintro ⟨e,b⟩ he
    obtain ⟨hM,hAt⟩ := Finset.mem_filter.mp he
    have hp := (Finset.mem_product.mp hM).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Q.mem_posEdges_iff e).mp hp,Finset.mem_univ _⟩,
      (Q.posEdge_vertex_value e hp b).symm.trans (congrArg Subtype.val hAt)⟩
  · rintro ⟨e,b⟩ _ ⟨d,c⟩ _ he
    have hE := congrArg Prod.fst he
    exact Prod.ext (Subtype.ext (Subtype.ext hE)) (congrArg (fun p : E × Bool => p.2) he)
  · rintro ⟨e,b⟩ he
    obtain ⟨hh,hV⟩ := Finset.mem_filter.mp he
    have hP := (Finset.mem_product.mp hh).1
    let d := Q.coreEdge hP
    have hd := (Q.mem_posEdges_iff d).mpr hP
    refine ⟨(d,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd,Finset.mem_univ _⟩,?_⟩,rfl⟩
    exact Subtype.ext ((Q.posEdge_vertex_value d hd b).trans hV)

theorem negEdges_degree (v : ↥Q.core) :
    Q.quotient.subgraphDegree Q.quotient.negEdges v =
      G.subgraphDegree (A \ G.positiveCycleCore A) v.val := by
  classical
  have hPsub : G.positiveCycleCore A ⊆ A := fun e he =>
    (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp he).1).1
  have hOrig := G.subgraphDegree_union
    (Finset.disjoint_sdiff : Disjoint (G.positiveCycleCore A) (A \ G.positiveCycleCore A)) v.val
  rw [Finset.union_sdiff_of_subset hPsub] at hOrig
  have hQdj : Disjoint Q.PosEdges Q.quotient.negEdges := Finset.disjoint_left.mpr
    (fun d hd hN => (Q.quotient.mem_positiveOn.mp hd).2 ((Q.quotient.mem_negEdges d).mp hN))
  have hQu : Q.PosEdges ∪ Q.quotient.negEdges = Finset.univ := by
    ext d
    by_cases hN : Q.quotient.negative d <;> simp [Q.quotient.mem_positiveOn,PosEdges,hN]
  have hQuSum := Q.quotient.subgraphDegree_union hQdj v
  rw [hQu,Q.quotient.subgraphDegree_univ,Q.posEdges_degree] at hQuSum
  have hDeg := Q.degree_eq v
  change Q.quotient.degree v = G.subgraphDegree A v.val at hDeg
  omega

variable {k : ℕ} {T : PairTerminals (↥Q.core) k}
variable (M : OrderedPairMinor Q.quotient Q.PosEdges T)

noncomputable def finalCoreEdges : Finset ↥(Q.retained M) :=
  projectSupport (Q.retained M) (Q.minorKept M)

noncomputable def finalExtraEdges : Finset ↥(Q.retained M) :=
  projectSupport (Q.retained M) (A \ G.positiveCycleCore A)

theorem finalExtraEdges_ambient_subset : A \ G.positiveCycleCore A ⊆ Q.retained M := by
  intro e he
  obtain ⟨hA,hN⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨hA,fun h => hN (Finset.mem_sdiff.mp h).1⟩

theorem finalCoreExtra_disjoint : Disjoint (Q.finalCoreEdges M) (Q.finalExtraEdges M) := by
  apply Finset.disjoint_left.mpr
  intro e hK hX
  exact (Finset.mem_sdiff.mp (mem_projectSupport.mp hX)).2
    (Q.minorKept_subset M (mem_projectSupport.mp hK))

theorem finalCoreExtra_union : Q.finalCoreEdges M ∪ Q.finalExtraEdges M = Finset.univ := by
  classical
  ext e
  simp only [Finset.mem_union,finalCoreEdges,finalExtraEdges,mem_projectSupport,Finset.mem_univ,iff_true]
  by_cases hP : e.val ∈ G.positiveCycleCore A
  · apply Or.inl
    by_contra h
    exact (Finset.mem_sdiff.mp e.property).2 (Finset.mem_sdiff.mpr ⟨hP,h⟩)
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp e.property).1,hP⟩)

theorem finalCoreEdges_degree (v : Fin M.vertexCount) :
    (G.supportQuotient (Q.contracted M) (Q.retained M)).subgraphDegree (Q.finalCoreEdges M)
      (Q.minorVertex M v) = (quotientBy Q.quotient M.owner M.retained).degree v := by
  classical
  let H := G.supportQuotient (Q.contracted M) (Q.retained M)
  let K := quotientBy Q.quotient M.owner M.retained
  change H.subgraphDegree (Q.finalCoreEdges M) (Q.minorVertex M v) = K.degree v
  rw [← K.subgraphDegree_univ]
  unfold subgraphDegree
  symm
  apply Finset.card_bij (fun (a : Incidence ↥M.retained) _ => (Q.minorEdge M a.1,a.2))
  · rintro ⟨e,b⟩ he
    have heV : K.vertex e b = v := (Finset.mem_filter.mp he).2
    have heK : Q.minorEdge M e ∈ Q.finalCoreEdges M :=
      mem_projectSupport.mpr ((Q.mem_minorKept M).mpr ⟨e.val,e.property,rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heK,Finset.mem_univ _⟩,
      (Q.minorEdge_vertex M e b).trans (congrArg (Q.minorVertex M) heV)⟩
  · rintro ⟨e,b⟩ _ ⟨d,c⟩ _ he
    exact Prod.ext (Q.minorEdge_injective M (congrArg Prod.fst he))
      (congrArg (fun p : ↥(Q.retained M) × Bool => p.2) he)
  · rintro ⟨e,b⟩ he
    obtain ⟨hM,hV⟩ := Finset.mem_filter.mp he
    obtain ⟨d,hd,hEq⟩ := (Q.mem_minorKept M).mp (mem_projectSupport.mp (Finset.mem_product.mp hM).1)
    let d' : ↥M.retained := ⟨d,hd⟩
    have he' : Q.minorEdge M d' = e := Subtype.ext hEq
    have hV' : H.vertex e b = Q.minorVertex M v := hV
    rw [← he',Q.minorEdge_vertex] at hV'
    refine ⟨(d',b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _,Finset.mem_univ _⟩,Q.minorVertex_injective M hV'⟩,?_⟩
    exact Prod.ext he' rfl

theorem finalExtraEdges_degree (v : Fin M.vertexCount) :
    (G.supportQuotient (Q.contracted M) (Q.retained M)).subgraphDegree (Q.finalExtraEdges M)
      (Q.minorVertex M v) =
      ((Q.quotient.negEdges.product (Finset.univ : Finset Bool)).filter
        (fun a => M.owner (Q.quotient.atVertex a) = v)).card := by
  classical
  let B := Q.contracted M
  let R := Q.retained M
  let C := A \ G.positiveCycleCore A
  let S := G.componentShore B Finset.univ (Q.minorVertex M v)
  let T₀ := Finset.univ.filter (fun u : ↥Q.core => M.owner u = v)
  have hMapping : T₀.map (Function.Embedding.subtype _) = S := by
    ext x
    simp only [Finset.mem_map,Function.Embedding.subtype_apply,T₀,Finset.mem_filter,Finset.mem_univ,
      true_and,S,G.mem_componentShore]
    constructor
    · rintro ⟨u,hu,rfl⟩
      apply (Q.componentEquiv M).injective
      change (Q.componentEquiv M) (G.supportComponentOf (Q.contracted M) u.val) =
        (Q.componentEquiv M) ((Q.componentEquiv M).symm (Sum.inl v))
      rw [Q.componentEquiv_mk,Q.liftedOwner_core,Equiv.apply_symm_apply,hu]
    · intro heq
      have hOwn := congrArg (Q.componentEquiv M) heq
      change Q.liftedOwner M x = (Q.componentEquiv M) ((Q.componentEquiv M).symm (Sum.inl v)) at hOwn
      rw [Equiv.apply_symm_apply] at hOwn
      by_cases hx : x ∈ Q.core
      · have ha := Q.liftedOwner_core M (⟨x,hx⟩ : ↥Q.core)
        rw [ha] at hOwn
        exact ⟨⟨x,hx⟩,Sum.inl.inj hOwn,rfl⟩
      · rw [Q.liftedOwner_outside M hx] at hOwn
        cases hOwn
  have hOriginal := G.sum_subgraphDegree_componentShore B C Finset.univ (fun _ _ _ => Finset.mem_univ _)
    (Q.minorVertex M v)
  change (∑ u ∈ S,G.subgraphDegree C u) = _ at hOriginal
  change (G.supportQuotient B R).subgraphDegree (projectSupport R C) (Q.minorVertex M v) = _
  rw [G.degree_project_self (B := B) (Q.finalExtraEdges_ambient_subset M),← hOriginal,← hMapping,Finset.sum_map]
  change (∑ u ∈ T₀, G.subgraphDegree C u.val) = _
  calc
    _ = ∑ u ∈ T₀, Q.quotient.subgraphDegree Q.quotient.negEdges u :=
      Finset.sum_congr rfl (fun u _ => (Q.negEdges_degree u).symm)
    _ = _ := sum_subgraphDegree_filter_fibre Q.quotient Q.quotient.negEdges M.owner v

end PositiveBridgeReduction
end Flow8.SignedGraph
