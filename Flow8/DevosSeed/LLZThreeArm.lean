import Flow8.DevosSeed.LLZThreeArmPaths
import Flow8.DevosSeed.LLZLocalLinks

/-! LLZ Claim 6.6.1. A cubic last-pair vertex has a nonperimeter
route to its mate, meeting an earlier pair's perimeter route exactly at
that vertex. The three exterior arms keep their original edge IDs. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}

namespace PartialPairMinor

variable (M : PartialPairMinor G A T)

structure LastThreeRoutes (d : Bool) where
  old : Fin m
  lastRoute : M.H.ActualWalk (M.owner (T (Fin.last m,d))) (M.owner (T (Fin.last m,!d)))
  oldRoute : M.H.ActualWalk (M.owner (T (old.castSucc,false))) (M.owner (T (old.castSucc,true)))
  last_simple : lastRoute.vertices.Nodup
  old_simple : oldRoute.vertices.Nodup
  last_nonrim : ∃ e, lastRoute.edges.head? = some e ∧ e ∉ M.boundary.perimeterEdges
  old_rim : ∀ e ∈ oldRoute.edges, e ∈ M.boundary.perimeterEdges
  meet : M.owner (T (Fin.last m,d)) ∈ oldRoute.vertices
  meet_only : ∀ v ∈ lastRoute.vertices, v ∈ oldRoute.vertices → v = M.owner (T (Fin.last m,d))

private theorem last_three_routes_of_origin
    (hm : 2 ≤ m) (d : Bool)
    (hNo : ¬ HasWeakTwoLinks G A T)
    (hInj : Function.Injective (M.owner ∘ T))
    (hRich : TerminalRichTwoCuts M.H Finset.univ (M.owner ∘ T))
    (hOrigin : ∃ t, (M.boundary.position t).val = 0)
    (h₃ : M.H.degree (M.owner (T (Fin.last m,d))) = 3) :
    Nonempty (M.LastThreeRoutes d) := by
  classical
  let B := M.boundary
  let x := M.owner (T (Fin.last m,d))
  let y := M.owner (T (Fin.last m,!d))
  obtain ⟨ix,hx⟩ := M.last_end_on_perimeter hm d hNo hInj hRich
  obtain ⟨iy,hy'⟩ := M.last_end_on_perimeter hm (!d) hNo hInj hRich
  have hy : B.vertexAt iy = y := by simpa [B,y] using hy'
  have hx : B.vertexAt ix = x := hx
  have hn : 2 ≤ B.length := by
    have hb := Fintype.card_le_of_injective B.position B.positionDistinct
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hb
    omega
  have hCirc := circuitOn_of_circular_indices M.H B.vertexAt B.edgeAt B.vertexDistinct
    B.edgeDistinct B.step (by omega : 0 < B.length)
  have hD (i : Fin B.length) : M.H.subgraphDegree B.perimeterEdges (B.vertexAt i) = 2 :=
    hCirc.degree _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hOld (i : Fin m × Bool) (b : Bool) :
      B.vertexAt (B.position i) ≠ M.owner (T (Fin.last m,b)) := by
    intro h
    have h' : M.owner (T (i.1.castSucc,i.2)) = M.owner (T (Fin.last m,b)) :=
      (B.terminalAt i).symm.trans h
    exact (Fin.castSucc_lt_last i.1).ne (congrArg Prod.fst (hInj h'))
  have hIx (i : Fin m × Bool) : ix ≠ B.position i := fun h =>
    hOld i d (h ▸ hx)
  have hIy (i : Fin m × Bool) : iy ≠ B.position i := fun h =>
    hOld i (!d) (h ▸ hy)
  have nil_approach {a : Fin B.length} {v : Fin M.vertexCount} (h : B.vertexAt a = v) :
      Nonempty (B.Approach v a) := by
    let p : M.H.ActualWalk v (B.vertexAt a) :=
      (Remaining.Data.Walk.nil (B.vertexAt a)).cast h rfl
    refine ⟨⟨p,by simp [p,vertices],?_⟩⟩
    intro j hj
    exact B.vertexDistinct (by simpa [p,vertices] using hj)
  obtain ⟨pa⟩ := nil_approach hx
  obtain ⟨pb⟩ := nil_approach hy
  have hSplitX := M.splits_of_approaches hNo d pa pb hIx hIy
  obtain ⟨z,hz,hzLabel⟩ := B.exists_second_attachment_at_cubic M.twoConnected M.subcubic hD hn ix
    (by simpa only [hx] using h₃)
  have hNotOld (a : Fin B.length) (ha : B.detourLabel (B.vertexAt ix) = B.detourLabel (B.vertexAt a))
      (u : Fin m × Bool) : a ≠ B.position u := by
    intro he
    have hIA : ix ≠ a := fun h => hIx u (h.trans he)
    obtain ⟨p⟩ := B.exists_detourPath_of_label M.subcubic (fun j => (hD j).ge) ha
    apply p.ne_degree_two_right B hIA (hD a).ge
    rw [he,B.terminalAt u]
    exact M.initialDegree u
  have hFind : ∃ a, B.detourLabel (B.vertexAt ix) = B.detourLabel (B.vertexAt a) ∧
      ¬ SplitsAllPairs B.position a iy := by
    by_contra! hAll
    let I : Finset (Fin B.length) := Finset.univ.filter
      (fun i => B.detourLabel (B.vertexAt ix) = B.detourLabel (B.vertexAt i))
    have hMem (i : Fin B.length) :
        i ∈ I ↔ B.detourLabel (B.vertexAt ix) = B.detourLabel (B.vertexAt i) := by simp [I]
    have hIn : ix ∈ I := (hMem _).mpr rfl
    have hZn : z ∈ I := (hMem _).mpr hzLabel
    let lo := I.min' ⟨ix,hIn⟩
    let hi := I.max' ⟨ix,hIn⟩
    have hLo : lo ∈ I := I.min'_mem _
    have hHi : hi ∈ I := I.max'_mem _
    have hLoHi (a : Fin B.length) (ha : a ∈ I) : InArc lo hi a :=
      ⟨I.min'_le _ ha,I.le_max' _ ha⟩
    have hLH : lo < hi := by
      apply lt_of_le_of_ne ((hLoHi ix hIn).1.trans (hLoHi ix hIn).2)
      intro e
      have ha := hLoHi ix hIn
      have hb := hLoHi z hZn
      exact hz ((le_antisymm (e ▸ hb.2) hb.1).trans (le_antisymm (e ▸ ha.2) ha.1).symm)
    have hL := (hMem _).mp hLo
    have hH := (hMem _).mp hHi
    have hSL : SplitsAllPairs B.position lo iy := hAll _ hL
    have hSH : SplitsAllPairs B.position hi iy := hAll _ hH
    have hFree := old_terminal_free_interval_of_two_splits B.position hLH
      (fun u => (hNotOld lo hL u).symm) (fun u => (hNotOld hi hH u).symm) hOrigin hSL hSH
    have hEnds := hL.symm.trans hH
    have hExt (a : Fin B.length)
        (ha : B.detourLabel (B.vertexAt a) = B.detourLabel (B.vertexAt lo)) : InArc lo hi a :=
      hLoHi a ((hMem _).mpr (hL.trans ha.symm))
    let X := B.detourShore lo hi
    have hRim (a : Fin B.length) : B.vertexAt a ∈ X ↔ InArc lo hi a :=
      (mem_intervalShore B.vertexAt B.detourLabel lo hi _).trans
        (hit_iff_inArc (B.detourLabel ∘ B.vertexAt) hEnds hExt B.nonInterlacing)
    have hOut : y ∉ X := by
      intro hyX
      have hr := (hRim iy).mp (hy.symm ▸ hyX)
      obtain ⟨u,_⟩ := hOrigin
      apply hSL u.1
      by_cases heq : lo = iy
      · subst iy
        have hEvery (v : Fin m × Bool) : InOpenCyclicArc lo lo (B.position v) := by
          simp only [InOpenCyclicArc,lt_irrefl,if_false]
          exact lt_or_gt_of_ne (hNotOld lo hL v)
        exact propext ⟨fun _ => hEvery _,fun _ => hEvery _⟩
      · have hlt : lo < iy := lt_of_le_of_ne hr.1 heq
        have hNone (v : Fin m × Bool) : ¬ InOpenCyclicArc lo iy (B.position v) := by
          simp only [InOpenCyclicArc,if_pos hlt]
          intro hv
          exact hFree v ⟨hv.1.le,hv.2.le.trans hr.2⟩
        exact propext ⟨fun h => (hNone _ h).elim,fun h => (hNone _ h).elim⟩
    have hOnly (e : Fin (m + 1) × Bool) (he : M.owner (T e) ∈ X) : e = (Fin.last m,d) := by
      obtain ⟨i,c⟩ := e
      refine Fin.lastCases (motive := fun i => M.owner (T (i,c)) ∈ X →
        (i,c) = (Fin.last m,d)) ?_ ?_ i he
      · by_cases h : c = d
        · subst c
          exact fun _ => rfl
        · have hBit : c = !d := Bool.eq_not_of_ne h
          exact fun h => (hOut (by simpa [y,hBit] using h)).elim
      · intro j hj
        have hj' : (M.owner ∘ initialPairs T) (j,c) ∈ X := hj
        exact (hFree (j,c) ((hRim _).mp ((B.terminalAt (j,c)).symm ▸ hj'))).elim
    exact B.detourShore_not_one_terminal hRich
      (OrderedBoundary.two_le_boundary_card_of_twoConnected M.twoConnected) hLH hEnds hExt
      (by obtain ⟨u,_⟩ := hOrigin; exact ⟨B.position u,hFree u⟩)
      (fun r s hr hs => (hOnly r hr).trans (hOnly s hs).symm)
  obtain ⟨a,ha,hFail⟩ := hFind
  have hXA : ix ≠ a := fun e => hFail (e ▸ hSplitX)
  obtain ⟨D⟩ := B.exists_detourPath_of_label M.subcubic (fun j => (hD j).ge) ha
  have hRoutes : ∃ i : Fin m, ∃ (r : B.RimPath a iy)
      (s : B.RimPath (B.position (i,false)) (B.position (i,true))),
      ∀ u ∈ r.walk.vertices, u ∉ s.walk.vertices := by
    by_cases hEq : a = iy
    · let i : Fin m := ⟨0,by omega⟩
      obtain ⟨s,hs⟩ := B.exists_rimPath_avoiding_index
        (a := B.position (i,false)) (b := B.position (i,true)) (c := iy)
        (fun h => Bool.false_ne_true (congrArg Prod.snd (B.positionDistinct h)))
        (hIy _).symm (hIy _).symm
      have he := congrArg B.vertexAt hEq
      let l : M.H.ActualWalk (B.vertexAt a) (B.vertexAt iy) :=
        (.nil (B.vertexAt a) : M.H.ActualWalk (B.vertexAt a) (B.vertexAt a)).cast rfl he
      let r : B.RimPath a iy := ⟨l,by simp [l,vertices],by simp [l,edges],
        fun u hu => ⟨a,(by simpa [l,vertices] using hu : u = B.vertexAt a).symm⟩⟩
      refine ⟨i,r,s,fun u hu hu' => ?_⟩
      have hv : u = B.vertexAt a := by simpa [r,l,vertices] using hu
      exact hs ((hv.trans he) ▸ hu')
    · unfold SplitsAllPairs at hFail
      push Not at hFail
      obtain ⟨i,hi⟩ := hFail
      obtain ⟨r,s,hs⟩ := B.exists_disjoint_rimPaths_of_nonalternation hEq
        (fun h => Bool.false_ne_true (congrArg Prod.snd (B.positionDistinct h)))
        (hNotOld a ha _) (hNotOld a ha _) (hIy _) (hIy _) hi
      exact ⟨i,r,s,hs⟩
  obtain ⟨i,r,s,hrs⟩ := hRoutes
  let L := D.walk.append r.walk
  let Q : M.H.ActualWalk (M.owner (T (i.castSucc,false))) (M.owner (T (i.castSucc,true))) :=
    s.walk.cast (B.terminalAt (i,false)) (B.terminalAt (i,true))
  have hOnly (u : Fin M.vertexCount) (hu : u ∈ L.vertices) (huQ : u ∈ Q.vertices) : u = x := by
    have huS : u ∈ s.walk.vertices := by simpa only [Q,vertices_cast] using huQ
    rcases (mem_vertices_append D.walk r.walk _).mp hu with hD' | hR'
    · obtain ⟨j,hj⟩ := s.rim_vertices _ huS
      rcases D.hit j (hj.symm ▸ hD') with rfl | rfl
      · exact hj.symm.trans hx
      · exact (hrs _ (hj ▸ r.walk.start_mem_vertices) huS).elim
    · exact (hrs _ hR' huS).elim
  have hMeet : x ∈ Q.vertices := by
    by_contra hn
    let P : M.H.ActualWalk x y := L.cast hx hy
    have hPv : P.vertices = L.vertices := vertices_cast L hx hy
    have hRv : P.reverse.vertices = P.vertices.reverse := vertices_reverse P
    have reorient :
        ∃ p : M.H.ActualWalk (M.owner (T (Fin.last m,false))) (M.owner (T (Fin.last m,true))),
          ∀ u, u ∈ p.vertices ↔ u ∈ L.vertices := by
      cases d
      · exact ⟨P,fun u => Iff.of_eq (congrArg (fun S : List (Fin M.vertexCount) => u ∈ S) hPv)⟩
      · exact ⟨P.reverse,fun u =>
          (Iff.of_eq (congrArg (fun S : List (Fin M.vertexCount) => u ∈ S) hRv)).trans
            (List.mem_reverse.trans
              (Iff.of_eq (congrArg (fun S : List (Fin M.vertexCount) => u ∈ S) hPv)))⟩
    obtain ⟨p,hp⟩ := reorient
    apply M.no_vertexDisjointTwoLinks hNo
    refine ⟨Fin.last m,i.castSucc,(Fin.castSucc_lt_last i).ne.symm,p,Q,
      fun _ _ => Finset.mem_univ _,fun _ _ => Finset.mem_univ _,?_⟩
    exact fun u hu hu' => hn (hOnly u ((hp u).mp hu) hu' ▸ hu')
  have hLS : L.vertices.Nodup := by
    apply append_vertices_nodup D.walk r.walk D.simple r.simple
    intro u hu hu'
    obtain ⟨j,hj⟩ := r.rim_vertices _ hu'
    rcases D.hit j (hj.symm ▸ hu) with rfl | rfl
    · exact (hrs _ hu' (hj ▸ (hx.symm ▸ (by simpa only [Q,vertices_cast] using hMeet)))).elim
    · exact hj.symm
  have hDN : D.walk.edges ≠ [] := D.walk.edges_ne_nil_of_endpoints_ne (fun h => hXA (B.vertexDistinct h))
  obtain ⟨e,b,p,_,hE,_⟩ := D.walk.exists_first_step hDN
  let P : M.H.ActualWalk x y := L.cast hx hy
  refine ⟨⟨i,P,Q,by simpa only [P,vertices_cast] using hLS,
    by simpa only [Q,vertices_cast] using s.simple,?_,?_,hMeet,?_⟩⟩
  · refine ⟨e,?_,?_⟩
    · simp [P,L,hE,edges_append]
    · intro h
      have hD' := D.edges_detour e (hE.symm ▸ List.mem_cons_self)
      obtain ⟨j,hj⟩ := (B.mem_perimeterEdges e).mp h
      exact (B.mem_detourEdges e).mp hD' j hj
  · exact fun e he => s.rim_edges e (by simpa only [Q,edges_cast] using he)
  · exact fun u hu huQ => hOnly u (by simpa only [P,vertices_cast] using hu) huQ

/-- LLZ's three-arm routes, without fixing a perimeter origin in advance. -/
theorem last_three_arm_geometry
    (hm : 2 ≤ m) (d : Bool)
    (hNo : ¬ HasWeakTwoLinks G A T)
    (hInj : Function.Injective (M.owner ∘ T))
    (hRich : TerminalRichTwoCuts M.H Finset.univ (M.owner ∘ T))
    (h₃ : M.H.degree (M.owner (T (Fin.last m,d))) = 3) :
    Nonempty (M.LastThreeRoutes d) := by
  classical
  let old : Fin m × Bool := (⟨0,by omega⟩,false)
  let start := M.boundary.position old
  let N : PartialPairMinor G A T := { M with boundary := M.boundary.rotate start }
  have hOrigin : ∃ t, (N.boundary.position t).val = 0 :=
    ⟨old,congrArg Fin.val (M.boundary.position_rotate_self old)⟩
  obtain ⟨R⟩ := N.last_three_routes_of_origin hm d hNo hInj hRich hOrigin h₃
  have hRim : N.boundary.perimeterEdges = M.boundary.perimeterEdges := by
    ext e
    simp only [OrderedBoundary.mem_perimeterEdges]
    refine ⟨?_,?_⟩
    · rintro ⟨i,hi⟩
      exact ⟨CircleInterval.rotate start i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := rotate_surjective start i
      exact ⟨j,by simpa only [N,OrderedBoundary.edgeAt_rotate,hj] using hi⟩
  exact ⟨⟨R.old,R.lastRoute,R.oldRoute,R.last_simple,R.old_simple,
    hRim ▸ R.last_nonrim,fun e he => hRim ▸ R.old_rim e he,R.meet,R.meet_only⟩⟩

end PartialPairMinor
end Flow8.DevosSeed.LinkageObstruction
