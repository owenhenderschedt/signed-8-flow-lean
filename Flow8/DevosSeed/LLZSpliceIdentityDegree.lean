import Flow8.DevosSeed.LLZOpenSpliceMinor
import Flow8.DevosSeed.LLZLocalDegree

/-! Reopening an entire original fibre with its identity vertex labels
restores every incidence degree there. -/

namespace Flow8.DevosSeed.LinkageObstruction.PartialPairMinor

open Flow8.SignedGraph
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m+1)}
variable (M : PartialPairMinor G A T) (hB : 2 ≤ M.boundary.length)

theorem splicedGraph_degree_inner_identity_univ
    (u : OwnerFiber M.owner (M.spliceOrigin hB)) :
    (M.splicedGraph hB id Finset.univ).degree (.inr u) = G.subgraphDegree A u.val := by
  classical
  let x := M.spliceOrigin hB
  let I := ↥(G.fiberEdges M.contraction x)
  let F := M.spliceFiber hB
  let K := M.spliceLocalGraph hB id (Finset.univ : Finset I)
  let hinge := refinementHinge (G := G) (R := M.retained) x
    (id : OwnerFiber M.owner x → OwnerFiber M.owner x)
  have hLocal : K.degree u = F.degree u := by
    unfold degree
    apply Finset.card_bij (fun (a : Incidence (↥(Finset.univ : Finset I))) _ =>
      (a.1.val,a.2))
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
    · intro a _ b _ h
      have hv : a.1.val = b.1.val := congrArg Prod.fst h
      have hb : a.2 = b.2 := congrArg (fun q : Incidence I => q.2) h
      exact Prod.ext (Subtype.ext hv) hb
    · rintro ⟨e,b⟩ hb
      exact ⟨(⟨e,Finset.mem_univ e⟩,b),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩,rfl⟩
  have hHinge : (M.H.hingeIncidences x hinge u).card = G.subgraphDegree M.retained u.val := by
    unfold subgraphDegree
    apply Finset.card_bij (fun (p : Incidence (↥M.retained)) _ => (p.1.val,p.2))
    · intro p hp
      obtain ⟨h,hh⟩ := (M.H.mem_hingeIncidences x hinge u p).mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.property,Finset.mem_univ _⟩,
        congrArg Subtype.val hh⟩
    · intro a _ b _ h
      have hv : a.1.val = b.1.val := congrArg Prod.fst h
      have hb : a.2 = b.2 := congrArg (fun q : Incidence E => q.2) h
      exact Prod.ext (Subtype.ext hv) hb
    · rintro ⟨e,b⟩ he
      obtain ⟨hp,hV⟩ := Finset.mem_filter.mp he
      let f : ↥M.retained := ⟨e,(Finset.mem_product.mp hp).1⟩
      have hh : M.H.vertex f b = x := (congrArg M.owner hV).trans u.property
      exact ⟨(f,b),(M.H.mem_hingeIncidences x hinge _ _).mpr ⟨hh,Subtype.ext hV⟩,rfl⟩
  calc
    _ = K.degree u + (M.H.hingeIncidences x hinge u).card :=
      M.H.spliceVertex_degree_inner K x hinge u
    _ = F.degree u + G.subgraphDegree M.retained u.val := congrArg₂ Nat.add hLocal hHinge
    _ = _ := (G.subgraphDegree_eq_fiberGraph_add_retained M.contraction x u).symm

end Flow8.DevosSeed.LinkageObstruction.PartialPairMinor
