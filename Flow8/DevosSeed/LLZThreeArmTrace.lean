import Flow8.DevosSeed.LLZThreeArm

/-! Trace the three departing concrete edges of the LLZ routes, without
forgetting the old retained edge identities or incidence choices. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E W : Type*} {G : SignedGraph V E} [DecidableEq E]

theorem exists_fiberArm_of_simple_walk {R : Finset E} {owner : V → W}
    {x : W} {z : V} (p : (quotientBy G owner R).ActualWalk x (owner z))
    (hp : p.vertices.Nodup) (hx : x ≠ owner z) :
    ∃ a : FiberArm G (R := R) owner x z,
      p.edges = a.edge :: a.tail.edges ∧ p.vertices = x :: a.tail.vertices := by
  obtain ⟨e,b,q,hE,hP,hV⟩ := p.exists_first_step (p.edges_ne_nil_of_endpoints_ne hx)
  have hAvoid : x ∉ q.vertices := (List.nodup_cons.mp (hV ▸ hp)).1
  exact ⟨⟨e,b,hE,q,hAvoid⟩,hP,hV⟩

theorem FiberArm.edge_ne_of_disjoint_tails {R : Finset E} {owner : V → W}
    {x : W} {z z' : V} (a : FiberArm G (R := R) owner x z)
    (b : FiberArm G (R := R) owner x z')
    (h : ∀ v ∈ a.tail.vertices, v ∉ b.tail.vertices) :
    a.edge ≠ b.edge := by
  intro he
  have hBits : a.bit = b.bit := by
    by_contra hn
    have hb := Bool.eq_not_of_ne (Ne.symm hn)
    have hX : owner (G.vertex a.edge.val (!a.bit)) = x := by
      rw [he,← hb]
      exact b.starts
    exact a.avoids (Eq.mp (congrArg (fun v : W => v ∈ a.tail.vertices) hX) a.tail.start_mem_vertices)
  have hEq : owner (G.vertex a.edge.val (!a.bit)) =
      owner (G.vertex b.edge.val (!b.bit)) := by rw [he,hBits]
  exact h _ a.tail.start_mem_vertices
    (Eq.mp (congrArg (fun v : W => v ∈ b.tail.vertices) hEq.symm) b.tail.start_mem_vertices)

namespace PartialPairMinor

variable [Fintype V] [Fintype E] [DecidableEq V]
variable {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)} (M : PartialPairMinor G A T)

/-- The three exterior arms for a degree-three last endpoint. The arm to
its mate starts outside the perimeter; the other two follow it. -/
structure LastExteriorArms (d : Bool) where
  old : Fin m
  toMate : FiberArm G (R := M.retained) M.owner (M.owner (T (Fin.last m,d))) (T (Fin.last m,!d))
  toOldFalse : FiberArm G (R := M.retained) M.owner (M.owner (T (Fin.last m,d))) (T (old.castSucc,false))
  toOldTrue : FiberArm G (R := M.retained) M.owner (M.owner (T (Fin.last m,d))) (T (old.castSucc,true))
  mate_nonrim : toMate.edge ∉ M.boundary.perimeterEdges
  oldFalse_rim : toOldFalse.edge ∈ M.boundary.perimeterEdges
  oldTrue_rim : toOldTrue.edge ∈ M.boundary.perimeterEdges
  mate_false_disjoint : ∀ v ∈ toMate.tail.vertices, v ∉ toOldFalse.tail.vertices
  mate_true_disjoint : ∀ v ∈ toMate.tail.vertices, v ∉ toOldTrue.tail.vertices
  false_true_disjoint : ∀ v ∈ toOldFalse.tail.vertices, v ∉ toOldTrue.tail.vertices

theorem LastThreeRoutes.exterior_arms {d : Bool} (R : M.LastThreeRoutes d)
    (hInj : Function.Injective (M.owner ∘ T)) : Nonempty (M.LastExteriorArms d) := by
  classical
  let x := M.owner (T (Fin.last m,d))
  have hMate : x ≠ M.owner (T (Fin.last m,!d)) := by
    intro hh
    have hBit := congrArg Prod.snd (hInj hh)
    cases d <;> contradiction
  have hOld (b : Bool) : x ≠ M.owner (T (R.old.castSucc,b)) := by
    intro h
    exact (Fin.castSucc_lt_last R.old).ne (congrArg Prod.fst (hInj h)).symm
  obtain ⟨a,haE,haV⟩ := exists_fiberArm_of_simple_walk R.lastRoute R.last_simple hMate
  obtain ⟨l,r,hQ⟩ := R.oldRoute.exists_splitAt R.meet
  have hFull : (l.append r).vertices.Nodup := hQ ▸ R.old_simple
  have hl : l.reverse.vertices.Nodup := by
    simpa using l.append_left_vertices_nodup r hFull
  have hr : r.vertices.Nodup := l.append_right_vertices_nodup r hFull
  obtain ⟨b,hbE,hbV⟩ := exists_fiberArm_of_simple_walk l.reverse hl (hOld false)
  obtain ⟨c,hcE,hcV⟩ := exists_fiberArm_of_simple_walk r hr (hOld true)
  have hm (u : Fin M.vertexCount) (hu : u ∈ a.tail.vertices) : u ∈ R.lastRoute.vertices :=
    haV.symm ▸ List.mem_cons_of_mem _ hu
  have hBL (u : Fin M.vertexCount) (hu : u ∈ b.tail.vertices) : u ∈ l.vertices := by
    have hu' : u ∈ l.reverse.vertices := hbV.symm ▸ List.mem_cons_of_mem _ hu
    simpa using hu'
  have hCR (u : Fin M.vertexCount) (hu : u ∈ c.tail.vertices) : u ∈ r.vertices :=
    hcV.symm ▸ List.mem_cons_of_mem _ hu
  have hOldL (u : Fin M.vertexCount) (hu : u ∈ l.vertices) : u ∈ R.oldRoute.vertices :=
    hQ.symm ▸ (mem_vertices_append l r _).mpr (Or.inl hu)
  have hOldR (u : Fin M.vertexCount) (hu : u ∈ r.vertices) : u ∈ R.oldRoute.vertices :=
    hQ.symm ▸ (mem_vertices_append l r _).mpr (Or.inr hu)
  refine ⟨⟨R.old,a,b,c,?_,?_,?_,?_,?_,?_⟩⟩
  · obtain ⟨e,he,hn⟩ := R.last_nonrim
    rw [haE,List.head?_cons] at he
    exact (Option.some.inj he).symm ▸ hn
  · apply R.old_rim
    rw [hQ,edges_append]
    have hh : b.edge ∈ l.reverse.edges := hbE.symm ▸ List.mem_cons_self
    exact List.mem_append_left _ (by simpa using hh)
  · apply R.old_rim
    rw [hQ,edges_append]
    exact List.mem_append_right _ (hcE.symm ▸ List.mem_cons_self)
  · intro u hu h
    exact a.avoids (R.meet_only u (hm u hu) (hOldL u (hBL u h)) ▸ hu)
  · intro u hu h
    exact a.avoids (R.meet_only u (hm u hu) (hOldR u (hCR u h)) ▸ hu)
  · intro u hu h
    exact b.avoids (l.append_common_eq_of_nodup r hFull u (hBL u hu) (hCR u h) ▸ hu)

/-- Claim 6.6.1, in the exact exterior-arm interface used by the local
non-linkage contradiction. -/
theorem last_exterior_arms
    (hm : 2 ≤ m) (d : Bool)
    (hNo : ¬ HasWeakTwoLinks G A T)
    (hInj : Function.Injective (M.owner ∘ T))
    (hRich : TerminalRichTwoCuts M.H Finset.univ (M.owner ∘ T))
    (h₃ : M.H.degree (M.owner (T (Fin.last m,d))) = 3) :
    Nonempty (M.LastExteriorArms d) := by
  obtain ⟨R⟩ := M.last_three_arm_geometry hm d hNo hInj hRich h₃
  exact R.exterior_arms M hInj

end PartialPairMinor
end Flow8.DevosSeed.LinkageObstruction
