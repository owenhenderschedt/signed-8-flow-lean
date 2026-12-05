import Flow8.DevosSeed.LLZExterior
import Flow8.DevosSeed.LLZThreeArmLocal
import Flow8.DevosSeed.LLZLastOnBoundary

/-! The two local exterior ports at a degree-two vertex where a new
terminal was identified with an old terminal. This is the local
non-linkage and exact support setup of LLZ Claim 6.4. -/

namespace Flow8.DevosSeed.LinkageObstruction.PartialPairMinor

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable (M : PartialPairMinor G A T)

structure FusedExterior (j : Fin m) (c d : Bool) where
  fused : M.owner (T (j.castSucc,c)) = M.owner (T (Fin.last m,d))
  toNew : ↥M.retained
  newBit : Bool
  toOld : ↥M.retained
  oldBit : Bool
  distinct : toNew ≠ toOld
  newInside : M.owner (G.vertex toNew.val newBit) = M.owner (T (Fin.last m,d))
  oldInside : M.owner (G.vertex toOld.val oldBit) = M.owner (T (Fin.last m,d))
  newOutside : M.owner (G.vertex toNew.val (!newBit)) ≠ M.owner (T (Fin.last m,d))
  oldOutside : M.owner (G.vertex toOld.val (!oldBit)) ≠ M.owner (T (Fin.last m,d))
  portsDistinct : G.vertex toNew.val newBit ≠ G.vertex toOld.val oldBit
  newRoute : G.ActualWalk (T (Fin.last m,!d)) (G.vertex toNew.val newBit)
  oldRoute : G.ActualWalk (T (j.castSucc,!c)) (G.vertex toOld.val oldBit)
  newRouteSupport : ∀ e ∈ newRoute.edges, e ∈ A ∧ e ∉ G.fiberEdges M.contraction (M.owner (T (Fin.last m,d)))
  oldRouteSupport : ∀ e ∈ oldRoute.edges, e ∈ A ∧ e ∉ G.fiberEdges M.contraction (M.owner (T (Fin.last m,d)))
  disjoint : ∀ e ∈ newRoute.edges, e ∉ oldRoute.edges

variable {M}

namespace FusedExterior

variable {j : Fin m} {c d : Bool} (D : M.FusedExterior j c d)

abbrev origin (_D : M.FusedExterior j c d) := M.owner (T (Fin.last m,d))

def localTerminals : PairTerminals (OwnerFiber M.owner D.origin) 2 := fun t =>
  if t.1 = 0 then
    if t.2 then ⟨G.vertex D.toNew.val D.newBit,D.newInside⟩ else ⟨T (Fin.last m,d),rfl⟩
  else
    if t.2 then ⟨G.vertex D.toOld.val D.oldBit,D.oldInside⟩ else ⟨T (j.castSucc,c),D.fused⟩

@[simp] theorem localTerminals_new : D.localTerminals (0,false) = ⟨T (Fin.last m,d),rfl⟩ := rfl
@[simp] theorem localTerminals_newPort :
    D.localTerminals (0,true) = ⟨G.vertex D.toNew.val D.newBit,D.newInside⟩ := rfl
@[simp] theorem localTerminals_old : D.localTerminals (1,false) = ⟨T (j.castSucc,c),D.fused⟩ := rfl
@[simp] theorem localTerminals_oldPort :
    D.localTerminals (1,true) = ⟨G.vertex D.toOld.val D.oldBit,D.oldInside⟩ := rfl

theorem no_local_two_links (hNo : ¬ HasWeakTwoLinks G A T) :
    ¬ HasWeakTwoLinks (G.fiberGraph M.contraction D.origin) Finset.univ D.localTerminals := by
  apply no_fiberGraph_two_links_of_no_connectors G M.contraction
  intro p q hp hq hDis
  let P : G.ActualWalk (T (Fin.last m,d)) (T (Fin.last m,!d)) := p.append D.newRoute.reverse
  let Q : G.ActualWalk (T (j.castSucc,c)) (T (j.castSucc,!c)) := q.append D.oldRoute.reverse
  have hRN (e : E) : e ∈ D.newRoute.reverse.edges ↔ e ∈ D.newRoute.edges := by
    rw [Remaining.Data.Walk.edges_reverse]
    exact List.mem_reverse
  have hRO (e : E) : e ∈ D.oldRoute.reverse.edges ↔ e ∈ D.oldRoute.edges := by
    rw [Remaining.Data.Walk.edges_reverse]
    exact List.mem_reverse
  let X := G.fiberEdges M.contraction D.origin
  have hL : X ⊆ A := fun e he => ((G.mem_fiberEdges M.contraction D.origin e).mp he).1
  have hPM (e : E) : e ∈ P.edges ↔ e ∈ p.edges ∨ e ∈ D.newRoute.edges := by
    have hE : P.edges = p.edges ++ D.newRoute.reverse.edges := edges_append p D.newRoute.reverse
    rw [hE,List.mem_append,hRN]
  have hQM (e : E) : e ∈ Q.edges ↔ e ∈ q.edges ∨ e ∈ D.oldRoute.edges := by
    have hE : Q.edges = q.edges ++ D.oldRoute.reverse.edges := edges_append q D.oldRoute.reverse
    rw [hE,List.mem_append,hRO]
  have hpA : ∀ e ∈ P.edges, e ∈ A := by
    intro e he
    exact ((hPM e).mp he).elim (fun h => hL (hp e h)) (fun h => (D.newRouteSupport e h).1)
  have hqA : ∀ e ∈ Q.edges, e ∈ A := by
    intro e he
    exact ((hQM e).mp he).elim (fun h => hL (hq e h)) (fun h => (D.oldRouteSupport e h).1)
  have hPQ : ∀ e ∈ P.edges, e ∉ Q.edges := by
    intro e he hf
    rcases (hPM e).mp he with he | he <;> rcases (hQM e).mp hf with hf | hf
    · exact hDis e he hf
    · exact (D.oldRouteSupport e hf).2 (hp e he)
    · exact (D.newRouteSupport e he).2 (hq e hf)
    · exact D.disjoint e he hf
  let P' : G.ActualWalk (T (Fin.last m,false)) (T (Fin.last m,true)) :=
    if hd : d then P.reverse.cast (by simp [hd]) (by simp [hd])
    else P.cast (by simp [hd]) (by simp [hd])
  let Q' : G.ActualWalk (T (j.castSucc,false)) (T (j.castSucc,true)) :=
    if hc : c then Q.reverse.cast (by simp [hc]) (by simp [hc])
    else Q.cast (by simp [hc]) (by simp [hc])
  have hpE (e : E) : e ∈ P'.edges ↔ e ∈ P.edges := by
    dsimp only [P']
    split
    · rw [edges_cast,Remaining.Data.Walk.edges_reverse]
      exact List.mem_reverse
    · rw [edges_cast]
  have hqE (e : E) : e ∈ Q'.edges ↔ e ∈ Q.edges := by
    dsimp only [Q']
    split
    · rw [edges_cast,Remaining.Data.Walk.edges_reverse]
      exact List.mem_reverse
    · rw [edges_cast]
  exact hNo (weakLinks_of_disjoint_walks G (Fin.castSucc_lt_last j).ne.symm P' Q'
    (fun e he => hpA e ((hpE e).mp he)) (fun e he => hqA e ((hqE e).mp he))
    (fun e he hf => hPQ e ((hpE e).mp he) ((hqE e).mp hf)))

end FusedExterior

/-- The distinct mates of two fused marks have two exterior paths to
on-fiber ports, and their concrete crossing edges were retained in the
old quotient. -/
theorem exists_fused_exterior (M : PartialPairMinor G A T) {j : Fin m} {c d : Bool}
    (hTwo : Linkage.TwoConnected (G.underlyingOn (↑A : Set E)))
    (hT : Function.Injective T)
    (hFuse : M.owner (T (j.castSucc,c)) = M.owner (T (Fin.last m,d)))
    (hM₁ : M.owner (T (Fin.last m,!d)) ≠ M.owner (T (Fin.last m,d)))
    (hM₂ : M.owner (T (j.castSucc,!c)) ≠ M.owner (T (Fin.last m,d))) :
    Nonempty (M.FusedExterior j c d) := by
  classical
  let x := M.owner (T (Fin.last m,d))
  let u := T (Fin.last m,!d)
  let v := T (j.castSucc,!c)
  have huv : u ≠ v := fun h => (Fin.castSucc_lt_last j).ne (congrArg Prod.fst (hT h)).symm
  have hx : ∃ a b : OwnerFiber M.owner x, a ≠ b :=
    ⟨⟨T (Fin.last m,d),rfl⟩,⟨T (j.castSucc,c),hFuse⟩,
      fun he => (Fin.castSucc_lt_last j).ne (congrArg Prod.fst (hT (congrArg Subtype.val he))).symm⟩
  obtain ⟨a,b,hab,P,Q,hP,hQ,hOnlyP,hOnlyQ,hDis⟩ :=
    exists_two_exterior_fiber_links G M.contraction hTwo huv hM₁ hM₂ hx
  let S := SupportContraction.pullbackShore M.owner ({x} : Finset (Fin M.vertexCount))
  have hS (y : V) : y ∈ S ↔ M.owner y = x := by simp [S]
  have hEdge {u : V} {a : OwnerFiber M.owner x} (hu : M.owner u ≠ x) (p : G.ActualWalk u a.val)
      (hp : ∀ e ∈ p.edges, e ∈ A) (h : ∀ y ∈ p.vertices, M.owner y = x → y = a.val) :
      ∃ (e : ↥M.retained) (d : Bool), e.val ∈ p.edges ∧
        G.vertex e.val d = a.val ∧ M.owner (G.vertex e.val (!d)) ≠ x := by
    obtain ⟨e,he,hC,d,hEq,hOut⟩ := exists_entering_edge_of_exterior_walk G p hp
      (fun hu' => hu ((hS _).mp hu')) ((hS _).mpr a.property) (fun y hy hyS => h y hy ((hS _).mp hyS))
    have hA := (G.mem_boundaryOn.mp hC).1
    have h1 : M.owner (G.vertex e d) = x := hEq.symm ▸ a.property
    have ho : M.owner (G.vertex e (!d)) ≠ x := fun h => hOut ((hS _).mpr h)
    have hR : e ∈ M.retained := by
      by_contra hn
      have hI := M.contraction.deletedInternal e hA hn
      cases d
      · exact ho (hI.symm.trans h1)
      · exact ho (hI.trans h1)
    exact ⟨⟨e,hR⟩,d,he,hEq,ho⟩
  obtain ⟨e,d₁,he,hEa,heO⟩ := hEdge hM₁ P (fun e he => (hP e he).1) hOnlyP
  obtain ⟨f,d₂,hf,hFb,hfO⟩ := hEdge hM₂ Q (fun e he => (hQ e he).1) hOnlyQ
  have hNE : e ≠ f := by
    intro heq
    exact hDis _ (P.end_mem_vertices_of_edge he false) (Q.end_mem_vertices_of_edge (heq.symm ▸ hf) false)
  refine ⟨⟨hFuse,e,d₁,f,d₂,hNE,?_,?_,heO,hfO,(fun h => hab (Subtype.ext (hEa.symm.trans (h.trans hFb)))), P.cast rfl hEa.symm,Q.cast rfl hFb.symm,?_,?_,?_⟩⟩
  · rw [hEa]
    exact a.property
  · rw [hFb]
    exact b.property
  · simpa only [edges_cast] using hP
  · simpa only [edges_cast] using hQ
  · intro e he hf
    have he' : e ∈ P.edges := by simpa only [edges_cast] using he
    have hf' : e ∈ Q.edges := by simpa only [edges_cast] using hf
    exact hDis _ (P.end_mem_vertices_of_edge he' false) (Q.end_mem_vertices_of_edge hf' false)

end Flow8.DevosSeed.LinkageObstruction.PartialPairMinor
