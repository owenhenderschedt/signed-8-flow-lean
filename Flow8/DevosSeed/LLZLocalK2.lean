import Flow8.DevosSeed.LLZLocalDegree

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T}

namespace PartialPairMinor.LastExteriorArms

variable {d : Bool} (D : M.LastExteriorArms d)

theorem localGraph_subcubic (hSub : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∀ u, D.localGraph.degree u ≤ 3 := by
  intro u
  have h : G.subgraphDegree A u.val = D.localGraph.degree u + G.subgraphDegree M.retained u.val :=
    G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.oldOwner u
  have hu := hSub u.val
  omega

/-- On a two-vertex bridge fibre the original mark is incident to
exactly one of the three old edges, and it has to be a rim edge.
Otherwise both prohibited local connectors are zero-edge paths. -/
theorem localK2_mark_at_one_rim_port
    (hNo : ¬ HasWeakTwoLinks G A T) (h₃ : M.H.degree D.oldOwner = 3)
    (hSize : Fintype.card (OwnerFiber M.owner D.oldOwner) = 2)
    (hMark : G.subgraphDegree A D.originalMark = 2)
    (hLocal : D.localGraph.degree (⟨D.originalMark,rfl⟩ : OwnerFiber M.owner D.oldOwner) = 1) :
    D.toMate.port ≠ D.originalMark ∧
      ((D.toOldFalse.port = D.originalMark ∧ D.toOldTrue.port ≠ D.originalMark) ∨
       (D.toOldTrue.port = D.originalMark ∧ D.toOldFalse.port ≠ D.originalMark)) := by
  classical
  let U := OwnerFiber M.owner D.oldOwner
  let mark : U := ⟨D.originalMark,rfl⟩
  have hR : G.subgraphDegree M.retained D.originalMark = 1 := by
    have h : G.subgraphDegree A D.originalMark =
        D.localGraph.degree mark + G.subgraphDegree M.retained D.originalMark :=
      G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.oldOwner mark
    have h' : D.localGraph.degree mark = 1 := hLocal
    omega
  have not_two {z w : V} (a : FiberArm G (R := M.retained) M.owner D.oldOwner z)
      (b : FiberArm G (R := M.retained) M.owner D.oldOwner w)
      (hAB : a.edge ≠ b.edge) (ha : a.port = D.originalMark) (hb : b.port = D.originalMark) : False := by
    have h := G.two_le_subgraphDegree_of_incidence_ne a.edge.property b.edge.property ha hb
      (fun h => hAB (Subtype.ext (congrArg Prod.fst h)))
    omega
  have hA := D.toMate.edge_ne_of_disjoint_tails D.toOldFalse D.mate_false_disjoint
  have hB := D.toMate.edge_ne_of_disjoint_tails D.toOldTrue D.mate_true_disjoint
  have hC := D.toOldFalse.edge_ne_of_disjoint_tails D.toOldTrue D.false_true_disjoint
  have hMate : D.toMate.port ≠ D.originalMark := by
    intro hMate
    have hnF : D.toOldFalse.port ≠ D.originalMark :=
      fun h => not_two _ _ hA hMate h
    have hnT : D.toOldTrue.port ≠ D.originalMark :=
      fun h => not_two _ _ hB hMate h
    let u : U := ⟨D.toOldFalse.port,D.toOldFalse.starts⟩
    let v : U := ⟨D.toOldTrue.port,D.toOldTrue.starts⟩
    have hUV : u = v := by
      by_contra hne
      have hU : u ≠ mark := fun h => hnF (congrArg Subtype.val h)
      have hV : v ≠ mark := fun h => hnT (congrArg Subtype.val h)
      have hCard : ({u,v,mark} : Finset U).card = 3 := by
        simp [Finset.card_insert_of_notMem,hne,hU,hV]
      have hLe := Finset.card_le_univ (s := ({u,v,mark} : Finset U))
      change Fintype.card U = 2 at hSize
      omega
    let t := D.localPairTerminals
    have h₀ : t (0,false) = t (0,true) := Subtype.ext hMate.symm
    have h₁ : t (1,false) = t (1,true) := hUV
    let p : D.localGraph.ActualWalk (t (0,false)) (t (0,true)) :=
      (Remaining.Data.Walk.nil (t (0,false))).cast rfl h₀
    let q : D.localGraph.ActualWalk (t (1,false)) (t (1,true)) :=
      (Remaining.Data.Walk.nil (t (1,false))).cast rfl h₁
    have hp : p.edges = [] := edges_cast (.nil (t (0,false))) rfl h₀
    have hq : q.edges = [] := edges_cast (.nil (t (1,false))) rfl h₁
    exact D.no_local_two_links hNo ⟨0,1,by decide,p,q,hp.symm ▸ List.nodup_nil,hq.symm ▸ List.nodup_nil,
      fun e _ => Finset.mem_univ e,fun e _ => Finset.mem_univ e,
      fun e he => (List.not_mem_nil (hp ▸ he)).elim⟩
  refine ⟨hMate,?_⟩
  by_cases hF : D.toOldFalse.port = D.originalMark
  · exact Or.inl ⟨hF,fun hT => not_two _ _ hC hF hT⟩
  · by_cases hT : D.toOldTrue.port = D.originalMark
    · exact Or.inr ⟨hT,hF⟩
    · exfalso
      have h := D.retained_degree_zero_of_not_port h₃ mark hMate.symm (Ne.symm hF) (Ne.symm hT)
      change G.subgraphDegree M.retained D.originalMark = 0 at h
      omega

end PartialPairMinor.LastExteriorArms
end Flow8.DevosSeed.LinkageObstruction
