import Flow8.DevosSeed.LLZRestoreArms
import Flow8.DevosSeed.SignedRim

/-! Lift the original negative links into the signed quotient. Edges
have exactly their original identifiers, and bridge interiors are
distinct degree-two vertices off the ordered circular boundary. -/
namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem exists_project_supportQuotient_walk (G : SignedGraph V E)
    (B R : Finset E) {u v : V} (p : G.ActualWalk u v) (hp : ∀ e ∈ p.edges, e ∈ R) :
    ∃ q : (G.supportQuotient B R).ActualWalk (G.supportComponentOf B u) (G.supportComponentOf B v),
      q.edges.map Subtype.val = p.edges ∧
      q.vertices = p.vertices.map (G.supportComponentOf B) := by
  induction p with
  | nil u => exact ⟨.nil _,rfl,rfl⟩
  | cons e b t ih =>
    obtain ⟨q,hE,hV⟩ := ih (fun f hf => hp f (List.mem_cons_of_mem _ hf))
    let d : ↥R := ⟨e,hp e List.mem_cons_self⟩
    refine ⟨.cons d b q,?_,?_⟩
    · exact congrArg (fun l => e :: l) hE
    · exact congrArg (fun l => G.supportComponentOf B (G.vertex e b) :: l) hV

namespace PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk
open SimpleGraph

variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)
variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)
variable (M : OrderedPairMinor Q.quotient Q.PosEdges (Q.terminals F hNeg))

theorem terminal_owner_injective : Function.Injective (M.owner ∘ Q.terminals F hNeg) := by
  intro i j h
  apply M.boundary.positionDistinct
  exact M.boundary.vertexDistinct ((M.boundary.terminalAt i).trans
    (h.trans (M.boundary.terminalAt j).symm))

theorem componentOf_terminal (i : Fin k × Bool) :
    G.supportComponentOf (Q.contracted M) (Q.terminals F hNeg i).val =
      Q.rimVertexAt M (M.boundary.position i) := by
  apply (Q.componentEquiv M).injective
  rw [Q.componentEquiv_mk,Q.liftedOwner_core]
  change Sum.inl (M.owner (Q.terminals F hNeg i)) =
    (Q.componentEquiv M) ((Q.componentEquiv M).symm (.inl (M.boundary.vertexAt (M.boundary.position i))))
  rw [Equiv.apply_symm_apply,M.boundary.terminalAt]
  rfl

/-- Projection of original restored links is still injective on each
link and does not identify vertices of distinct links. -/
theorem negativeLinks_separated
    (hF : Function.Injective F) (i j : Fin k) {u v : V}
    (hu : u ∈ (Q.negativeLink F hNeg i).vertices)
    (hv : v ∈ (Q.negativeLink F hNeg j).vertices)
    (heq : G.supportComponentOf (Q.contracted M) u =
      G.supportComponentOf (Q.contracted M) v) :
    i = j ∧ u = v := by
  classical
  obtain ⟨b,huB⟩ := Q.negativeLink_vertex_cases F hNeg i u hu
  obtain ⟨c,hvC⟩ := Q.negativeLink_vertex_cases F hNeg j v hv
  have hLift : Q.liftedOwner M u = Q.liftedOwner M v := congrArg (Q.componentEquiv M) heq
  by_cases huU : u ∈ Q.core <;> by_cases hvU : v ∈ Q.core
  · have hU : u = (Q.terminals F hNeg (i,b)).val :=
      Arm.core_unique Q (Q.negativeArm F i b) huB huU
    have hV : v = (Q.terminals F hNeg (j,c)).val :=
      Arm.core_unique Q (Q.negativeArm F j c) hvC hvU
    rw [hU,hV,Q.liftedOwner_core,Q.liftedOwner_core] at hLift
    have hIx := Q.terminal_owner_injective F hNeg M (Sum.inl.inj hLift)
    exact ⟨congrArg Prod.fst hIx,hU.trans ((congrArg (fun d => (Q.terminals F hNeg d).val) hIx).trans hV.symm)⟩
  · rw [Q.liftedOwner_core M ⟨u,huU⟩, Q.liftedOwner_outside M hvU] at hLift
    cases hLift
  · rw [Q.liftedOwner_outside M huU, Q.liftedOwner_core M ⟨v,hvU⟩] at hLift
    cases hLift
  · rw [Q.liftedOwner_outside M huU,Q.liftedOwner_outside M hvU] at hLift
    have hv' : v = u := congrArg Subtype.val (Sum.inr.inj hLift).symm
    have hTerm : Q.terminals F hNeg (i,b) = Q.terminals F hNeg (j,c) := by
      obtain ⟨huW,hU⟩ := (Q.negativeArm F i b).fibre u huB
      obtain ⟨hvW,hV⟩ := (Q.negativeArm F j c).fibre u (hv' ▸ hvC)
      exact hU.symm.trans hV
    exact ⟨congrArg Prod.fst (Q.terminal_injective F hF hNeg hTerm),hv'.symm⟩

theorem negativeLink_mem_retained (i : Fin k) (e : E)
    (he : e ∈ (Q.negativeLink F hNeg i).edges) : e ∈ Q.retained M := by
  rcases Q.negativeLink_edge_cases F hNeg i e he with rfl | hB
  · exact Finset.mem_sdiff.mpr ⟨(F i).property,fun h => (Q.contracted_positive M _ h) (hNeg i)⟩
  · exact Finset.mem_sdiff.mpr ⟨(G.mem_positiveOn.mp (G.mem_positiveBridges.mp hB).1).1,
      fun h => (Finset.mem_sdiff.mp hB).2 (Finset.mem_sdiff.mp h).1⟩

/-- A restored vertex remains a singleton fibre of the final quotient. -/
theorem supportFibre_eq_singleton_of_outside {v : V} (hv : v ∉ Q.core) :
    G.supportFibre (Q.contracted M) (G.supportComponentOf (Q.contracted M) v) = {v} := by
  classical
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨G.mem_supportFibre.mpr rfl,?_⟩
  intro u hu
  have he := congrArg (Q.componentEquiv M) (G.mem_supportFibre.mp hu)
  change Q.liftedOwner M u = Q.liftedOwner M v at he
  by_cases hu' : u ∈ Q.core
  · rw [Q.liftedOwner_core M ⟨u,hu'⟩,Q.liftedOwner_outside M hv] at he
    cases he
  · rw [Q.liftedOwner_outside M hu',Q.liftedOwner_outside M hv] at he
    exact congrArg Subtype.val (Sum.inr.inj he)

/-- Every restored vertex keeps precisely its original support degree. -/
theorem degree_restored_outside {v : V} (hv : v ∉ Q.core) :
    (G.supportQuotient (Q.contracted M) (Q.retained M)).degree
      (G.supportComponentOf (Q.contracted M) v) = G.subgraphDegree A v := by
  classical
  let B := Q.contracted M
  let R := Q.retained M
  let H := G.supportQuotient B R
  let c := G.supportComponentOf B v
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  have hE : G.componentShore B Finset.univ c = G.supportFibre B c := by
    ext w
    simp
  have hC : G.componentShore B Finset.univ c = {v} :=
    hE.trans (Q.supportFibre_eq_singleton_of_outside F hNeg M hv)
  have hD := G.sum_subgraphDegree_componentShore B R Finset.univ (fun _ _ _ => Finset.mem_univ _) c
  rw [hC,Finset.sum_singleton] at hD
  change G.subgraphDegree R v = H.subgraphDegree Finset.univ c at hD
  rw [H.subgraphDegree_univ] at hD
  refine hD.symm.trans ?_
  unfold subgraphDegree
  congr 1
  ext ⟨e,b⟩
  simp only [Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_univ,and_true]
  change (e ∈ R ∧ G.vertex e b = v) ↔ (e ∈ A ∧ G.vertex e b = v)
  constructor
  · exact fun h => ⟨(Finset.mem_sdiff.mp h.1).1,h.2⟩
  · rintro ⟨he,hEq⟩
    refine ⟨Finset.mem_sdiff.mpr ⟨he,fun hh => hv ?_⟩,hEq⟩
    have hIn := (G.mem_edgesInside.mp (Q.core_inside (Finset.mem_sdiff.mp hh).1)).2
    cases b
    · exact hEq ▸ hIn.1
    · exact hEq ▸ hIn.2

theorem exists_restored_walk (i : Fin k) :
    ∃ p : (G.supportQuotient (Q.contracted M) (Q.retained M)).ActualWalk
        (Q.rimVertexAt M (M.boundary.position (i,false)))
        (Q.rimVertexAt M (M.boundary.position (i,true))),
      p.edges.map Subtype.val = (Q.negativeLink F hNeg i).edges ∧
      p.vertices = (Q.negativeLink F hNeg i).vertices.map (G.supportComponentOf (Q.contracted M)) := by
  obtain ⟨p,he,hv⟩ := G.exists_project_supportQuotient_walk (Q.contracted M) (Q.retained M)
    (Q.negativeLink F hNeg i) (Q.negativeLink_mem_retained F hNeg M i)
  exact ⟨p.cast (Q.componentOf_terminal F hNeg M (i,false)) (Q.componentOf_terminal F hNeg M (i,true)),
    by simpa using he,by simpa using hv⟩

end PositiveBridgeReduction
end Flow8.SignedGraph
