import Flow8.DevosSeed.LLZFinalQuotient
import Flow8.DevosSeed.ClaimFiveLinks

/-! The ends of each negative edge were moved through positive bridge
fibres. Restore the two concrete arms of its original subdivided path. -/
namespace Flow8.SignedGraph.PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)

abbrev ActiveVertex := ↥(G.wateringVertices A)

structure Arm (x : ActiveVertex (A := A) (G := G)) where
  path : G.ActualWalk x.val (Q.owner x).val
  simple : path.vertices.Nodup
  edge_bridge : ∀ e ∈ path.edges, e ∈ G.positiveBridges A
  fibre : ∀ v ∈ path.vertices, ∃ hv : v ∈ G.wateringVertices A, Q.owner ⟨v,hv⟩ = Q.owner x

/-- Each original active vertex is joined to its core representative
by a simple path of deleted positive bridges, within its own fibre. -/
noncomputable def arm (x : ActiveVertex (A := A) (G := G)) : Q.Arm x := by
  classical
  let y : ActiveVertex (A := A) (G := G) := ⟨(Q.owner x).val,Q.core_subset (Q.owner x).property⟩
  have he : Q.owner x = Q.owner y := (Q.fixes_core (Q.owner x)).symm
  have hR := (Q.owner_eq_iff x y).mp he
  have hPath := G.exists_actual_path_of_reachable (G.positiveBridges A) hR
  let p := hPath.choose
  have hP := hPath.choose_spec
  refine ⟨p,hP.1,hP.2.2,?_⟩
  intro v hv
  have hvR := G.actual_walk_reachable_of_mem p hP.2.2 hv
  have hvW : v ∈ G.wateringVertices A := by
    obtain ⟨q⟩ := hvR.symm
    cases q with
    | nil => exact x.property
    | cons hh _ =>
      obtain ⟨_,e,he,b,hv',_⟩ := hh
      have heA := (G.mem_positiveOn.mp (G.mem_positiveBridges.mp he).1).1
      exact hv' ▸ G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end heA b)
  exact ⟨hvW,((Q.owner_eq_iff x ⟨v,hvW⟩).mpr hvR).symm⟩

theorem Arm.core_unique {x : ActiveVertex (A := A) (G := G)} (H : Q.Arm x) {v : V}
    (hv : v ∈ H.path.vertices) (hc : v ∈ Q.core) : v = (Q.owner x).val := by
  obtain ⟨hW,hOwner⟩ := H.fibre v hv
  have he := Q.fixes_core ⟨v,hc⟩
  exact congrArg Subtype.val (he.symm.trans hOwner)

theorem Arm.disjoint {x y : ActiveVertex (A := A) (G := G)} (H : Q.Arm x) (K : Q.Arm y)
    (h : Q.owner x ≠ Q.owner y) {v : V} (hv : v ∈ H.path.vertices) :
    v ∉ K.path.vertices := by
  intro hK
  obtain ⟨h₀,he₀⟩ := H.fibre v hv
  obtain ⟨h₁,he₁⟩ := K.fibre v hK
  exact h (he₀.symm.trans he₁)

section Links

variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)

noncomputable abbrev negativeEnd (i : Fin k) (b : Bool) : ActiveVertex (A := A) (G := G) :=
  (G.activeGraph A).vertex (F i) b

theorem owner_negativeEnd (i : Fin k) (b : Bool) :
    Q.owner (negativeEnd F i b) = Q.terminals F hNeg (i,b) := rfl

noncomputable def negativeArm (i : Fin k) (b : Bool) :
    Q.Arm (negativeEnd F i b) :=
  Q.arm (negativeEnd F i b)

noncomputable def negativeLink (i : Fin k) :
    G.ActualWalk (Q.terminals F hNeg (i,false)).val (Q.terminals F hNeg (i,true)).val :=
  (Q.negativeArm F i false).path.reverse.append
    (.cons (F i).val false (Q.negativeArm F i true).path)

theorem negativeLink_edges (i : Fin k) :
    (Q.negativeLink F hNeg i).edges =
      (Q.negativeArm F i false).path.edges.reverse ++
        (F i).val :: (Q.negativeArm F i true).path.edges := by
  let l := (Q.negativeArm F i false).path
  let r := (Q.negativeArm F i true).path
  let q : G.ActualWalk (G.vertex (F i).val false) (Q.owner (negativeEnd F i true)).val :=
    .cons (F i).val false r
  exact (edges_append l.reverse q).trans (by change l.reverse.edges ++ (F i).val :: r.edges = _; rw [edges_reverse])

theorem negativeLink_vertex_cases (i : Fin k) (v : V)
    (hv : v ∈ (Q.negativeLink F hNeg i).vertices) :
    ∃ b, v ∈ (Q.negativeArm F i b).path.vertices := by
  change v ∈ ((Q.negativeArm F i false).path.reverse.append
    (.cons (F i).val false (Q.negativeArm F i true).path)).vertices at hv
  rcases (mem_vertices_append _ _ v).mp hv with hl | hr
  · exact ⟨false,by simpa using hl⟩
  · rcases List.mem_cons.mp hr with rfl | hw
    · exact ⟨false,(Q.negativeArm F i false).path.start_mem_vertices⟩
    · exact ⟨true,hw⟩

theorem negativeLink_simple (hF : Function.Injective F) (i : Fin k) :
    (Q.negativeLink F hNeg i).vertices.Nodup := by
  let L := Q.negativeArm F i false
  let R := Q.negativeArm F i true
  have ht := Q.terminal_injective F hF hNeg
  have hApart : Q.owner (negativeEnd F i false) ≠ Q.owner (negativeEnd F i true) :=
    fun h => Bool.false_ne_true (congrArg Prod.snd
      (ht (show Q.terminals F hNeg (i,false) = Q.terminals F hNeg (i,true) from h)))
  change (L.path.reverse.append (.cons (F i).val false R.path)).vertices.Nodup
  apply L.path.reverse.append_vertices_nodup
  · simpa using L.simple
  · apply List.nodup_cons.mpr
    exact ⟨Arm.disjoint Q L R hApart L.path.start_mem_vertices,R.simple⟩
  · intro v hL hR
    have hL' : v ∈ L.path.vertices := by simpa using hL
    rcases List.mem_cons.mp hR with heq | hr
    · exact heq
    · exact (Arm.disjoint Q L R hApart hL' hr).elim

theorem negativeLink_edge_cases (i : Fin k) (e : E)
    (he : e ∈ (Q.negativeLink F hNeg i).edges) : e = (F i).val ∨ e ∈ G.positiveBridges A := by
  rw [Q.negativeLink_edges F hNeg] at he
  rcases List.mem_append.mp he with h | h
  · exact Or.inr ((Q.negativeArm F i false).edge_bridge _ (by simpa using h))
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact Or.inr ((Q.negativeArm F i true).edge_bridge _ h)

theorem negativeLink_has_negative (i : Fin k) :
    (F i).val ∈ (Q.negativeLink F hNeg i).edges := by
  rw [Q.negativeLink_edges F hNeg]
  simp

end Links
end Flow8.SignedGraph.PositiveBridgeReduction
