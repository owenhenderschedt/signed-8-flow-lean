import Flow8.DevosSeed.LLZSplitApproaches
import Flow8.DevosSeed.CircularFrame
import Flow8.DevosSeed.LLZRotate
import Flow8.DevosSeed.TwoConnected

/-! The off-boundary case in LLZ Claim 6.5. The new vertex's extreme
attachments receive a second link from the other new vertex, forcing a
terminal-free gap and contradicting the two-edge-shore invariant. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval
open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk
open SimpleGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {k : ℕ} {T : PairTerminals V k}

namespace OrderedBoundary

variable (B : OrderedBoundary G T)

private theorem univ_underlying_eq :
    G.underlyingOn (↑(Finset.univ : Finset E) : Set E) = G.underlying := by
  ext a b
  simp [SignedGraph.underlyingOn,SignedGraph.underlying,SignedGraph.Adj]

theorem exists_approach (hConn : G.underlying.Preconnected) (z : V) (a : Fin B.length) :
    ∃ b, Nonempty (B.Approach z b) := by
  obtain ⟨p⟩ : (G.underlyingOn (↑(Finset.univ : Finset E) : Set E)).Reachable z (B.vertexAt a) :=
    (univ_underlying_eq (G := G)).symm ▸ hConn z (B.vertexAt a)
  obtain ⟨b,q,_⟩ := B.exists_approach_from_walk p
  exact ⟨b,⟨q⟩⟩

/-- An off-circle vertex has at least two different attachments in
its component after the perimeter edges are removed. -/
theorem two_attachments (hTwo : Linkage.TwoConnected G.underlying) (hn : 2 ≤ B.length)
    {z : V} (hZ : ∀ i, B.vertexAt i ≠ z) :
    ∃ a b : Fin B.length, a ≠ b ∧ B.detourLabel (B.vertexAt a) = B.detourLabel z ∧
      B.detourLabel (B.vertexAt b) = B.detourLabel z := by
  let i : Fin B.length := ⟨0,by omega⟩
  obtain ⟨a,⟨p⟩⟩ := B.exists_approach hTwo.connected z i
  have hTwo' : Linkage.TwoConnected (G.underlyingOn (↑(Finset.univ : Finset E) : Set E)) :=
    (univ_underlying_eq (G := G)).symm ▸ hTwo
  obtain ⟨q,hq⟩ := hTwo'.avoidsOne (B.vertexAt a) z (B.vertexAt (next a))
    (hZ a).symm (fun h => next_ne_self_of_two hn a (B.vertexDistinct h))
  obtain ⟨b,r,hr⟩ := B.exists_approach_from_walk q
  have hAB : a ≠ b := fun he => hq (he.symm ▸ hr _ r.walk.end_mem_vertices)
  exact ⟨a,b,hAB,(p.label_eq B hn).symm,(r.label_eq B hn).symm⟩

theorem extrema_of_attachments (hTwo : Linkage.TwoConnected G.underlying) (hn : 2 ≤ B.length)
    {z : V} (hZ : ∀ i, B.vertexAt i ≠ z) :
    ∃ a b : Fin B.length, a < b ∧
      B.detourLabel (B.vertexAt a) = B.detourLabel z ∧
      B.detourLabel (B.vertexAt b) = B.detourLabel z ∧
      ∀ i, B.detourLabel (B.vertexAt i) = B.detourLabel z → InArc a b i := by
  classical
  obtain ⟨u,v,huv,hu,hv⟩ := B.two_attachments hTwo hn hZ
  let I : Finset (Fin B.length) := Finset.univ.filter
    (fun i => B.detourLabel (B.vertexAt i) = B.detourLabel z)
  have hI (i : Fin B.length) : i ∈ I ↔ B.detourLabel (B.vertexAt i) = B.detourLabel z := by
    simp [I]
  have hNon : I.Nonempty := ⟨u,(hI _).mpr hu⟩
  let a := I.min' hNon
  let b := I.max' hNon
  have hA : a ∈ I := I.min'_mem hNon
  have hB : b ∈ I := I.max'_mem hNon
  have hBound (i : Fin B.length) (hi : i ∈ I) : a ≤ i ∧ i ≤ b :=
    ⟨I.min'_le i hi,I.le_max' i hi⟩
  have hLt : a < b := by
    have h₁ := hBound u ((hI _).mpr hu)
    have h₂ := hBound v ((hI _).mpr hv)
    have hAB : a ≤ b := h₁.1.trans h₁.2
    apply lt_of_le_of_ne hAB
    intro he
    exact huv ((le_antisymm (he ▸ h₁.2) h₁.1).trans
      (le_antisymm (he ▸ h₂.2) h₂.1).symm)
  exact ⟨a,b,hLt,(hI _).mp hA,(hI _).mp hB,fun i hi => hBound i ((hI _).mpr hi)⟩

/-- Two-connectedness guarantees that every nonempty proper shore has
at least two outgoing edges. The alternate route is built explicitly,
so repeated parallel edge identities are preserved. -/
theorem two_le_boundary_card_of_twoConnected (hTwo : Linkage.TwoConnected G.underlying)
    (S : Finset V) (hNon : S.Nonempty) (hProper : S ≠ Finset.univ) :
    2 ≤ (G.boundary S).card := by
  classical
  let A : Finset E := Finset.univ
  have hTwo' : Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) :=
    (univ_underlying_eq (G := G)).symm ▸ hTwo
  have hBridge : G.BridgelessOn A := by
    intro e _
    by_cases hEq : G.vertex e false = G.vertex e true
    · rw [hEq]
    obtain ⟨z,hz₀,hz₁⟩ := hTwo'.third _ _ hEq
    obtain ⟨p,hp⟩ := hTwo'.avoidsOne _ _ _ hEq hz₁
    obtain ⟨q,hq⟩ := hTwo'.avoidsOne _ _ _ hz₀ (Ne.symm hEq)
    obtain ⟨p',hpV,_,hpE⟩ := G.exists_lift_supported_walk A p
    obtain ⟨q',hqV,_,hqE⟩ := G.exists_lift_supported_walk A q
    exact (G.reachable_of_actualWalk (A.erase e) p' (fun f hf =>
      Finset.mem_erase.mpr ⟨fun h => hp (hpV ▸ p'.end_mem_vertices_of_edge (h ▸ hf) true),hpE f hf⟩)).trans
      (G.reachable_of_actualWalk (A.erase e) q' (fun f hf =>
      Finset.mem_erase.mpr ⟨fun h => hq (hqV ▸ q'.end_mem_vertices_of_edge (h ▸ hf) false),hqE f hf⟩))
  obtain ⟨v,hv⟩ := hNon
  have hOut : ∃ u : V, u ∉ S := by
    by_contra h
    exact hProper (Finset.eq_univ_of_forall (fun u => by by_contra hU; exact h ⟨u,hU⟩))
  obtain ⟨u,hu⟩ := hOut
  exact G.boundaryOn_card_ge_two_of_reachable hBridge (hTwo'.connected u v) hu hv

end OrderedBoundary

namespace PartialPairMinor

variable {A : Finset E} {m : ℕ} {T' : PairTerminals V (m + 1)}
variable (M : PartialPairMinor G A T')

/-- LLZ Claim 6.5 for either endpoint of the last pair, once
the Claim 6.4 distinctness and Claim 6.3 two-cut hypotheses hold. -/
theorem last_end_on_boundary
    (hm : 2 ≤ m) (d : Bool)
    (hNo : ¬ HasWeakTwoLinks G A T')
    (hInj : Function.Injective (M.owner ∘ T'))
    (hRich : TerminalRichTwoCuts M.H Finset.univ (M.owner ∘ T'))
    (hCuts : ∀ X : Finset (Fin M.vertexCount), X.Nonempty → X ≠ Finset.univ →
      2 ≤ (M.H.boundary X).card)
    (hOrigin : ∃ t, (M.boundary.position t).val = 0) :
    ∃ i, M.boundary.vertexAt i = M.owner (T' (Fin.last m,d)) := by
  classical
  by_contra hOutside
  let B := M.boundary
  let z := M.owner (T' (Fin.last m,d))
  let w := M.owner (T' (Fin.last m,!d))
  have hZ (i : Fin B.length) : B.vertexAt i ≠ z := fun h => hOutside ⟨i,h⟩
  have hn : 2 ≤ B.length := by
    have hb := Fintype.card_le_of_injective B.position B.positionDistinct
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hb
    omega
  have hCirc := circuitOn_of_circular_indices M.H B.vertexAt B.edgeAt B.vertexDistinct
    B.edgeDistinct B.step (by omega : 0 < B.length)
  have hD (i : Fin B.length) : 2 ≤ M.H.subgraphDegree B.perimeterEdges (B.vertexAt i) :=
    (hCirc.degree _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).ge
  have hMarkNe (t : Fin m × Bool) : w ≠ M.owner (initialPairs T' t) := by
    intro he
    have h := hInj he
    exact (Fin.castSucc_lt_last t.1).ne (congrArg Prod.fst h).symm
  have hApproach (u : Fin M.vertexCount) (i : Fin B.length) (p : B.Approach u i)
      (hNew : ∀ t, u ≠ M.owner (initialPairs T' t)) (t : Fin m × Bool) :
      i ≠ B.position t := by
    intro ht
    by_cases hAt : u = B.vertexAt i
    · exact hNew t (hAt.trans ((congrArg B.vertexAt ht).trans (B.terminalAt t)))
    · apply p.attachment_not_degree_two B hn hAt (hD i)
      simpa [ht,B.terminalAt t] using M.initialDegree t
  obtain ⟨a,b,hab,ha,hb,hEx⟩ := B.extrema_of_attachments M.twoConnected hn hZ
  obtain ⟨pa⟩ := B.exists_approach_of_label hZ M.subcubic hD ha.symm
  obtain ⟨pb⟩ := B.exists_approach_of_label hZ M.subcubic hD hb.symm
  obtain ⟨c,⟨pc⟩⟩ := B.exists_approach M.twoConnected.connected w a
  have hZNe (t : Fin m × Bool) : z ≠ M.owner (initialPairs T' t) :=
    fun he => hZ _ ((B.terminalAt t).trans he.symm)
  have haOrd := hApproach z a pa hZNe
  have hbOrd := hApproach z b pb hZNe
  have hcOrd := hApproach w c pc hMarkNe
  have haSplit := M.splits_of_approaches hNo d pa pc haOrd hcOrd
  have hbSplit := M.splits_of_approaches hNo d pb pc hbOrd hcOrd
  have hFree := old_terminal_free_interval_of_two_splits B.position hab
    (fun t => (haOrd t).symm) (fun t => (hbOrd t).symm) hOrigin haSplit hbSplit
  have hEnds := ha.trans hb.symm
  have hExt (i : Fin B.length) (h : B.detourLabel (B.vertexAt i) = B.detourLabel (B.vertexAt a)) :
      InArc a b i := hEx i (h.trans ha)
  let X := B.detourShore a b
  have hRim (i : Fin B.length) : B.vertexAt i ∈ X ↔ InArc a b i :=
    (mem_intervalShore B.vertexAt B.detourLabel a b _).trans
      (hit_iff_inArc (B.detourLabel ∘ B.vertexAt) hEnds hExt B.nonInterlacing)
  have hPartnerOut : w ∉ X := by
    intro hw
    have hReach : ∃ r, InArc a b r ∧ Nonempty (B.Approach w r) := by
      by_cases hR : ∃ i, B.vertexAt i = w
      · obtain ⟨i,hi⟩ := hR
        let p : M.H.ActualWalk w (B.vertexAt i) :=
          (Remaining.Data.Walk.nil (B.vertexAt i)).cast hi rfl
        have hPv : p.vertices = [B.vertexAt i] := vertices_cast _ _ _
        have hp : B.Approach w i := ⟨p,by simp [hPv],fun j hj => by
          apply B.vertexDistinct
          simpa only [hPv,List.mem_singleton] using hj⟩
        exact ⟨i,(hRim i).mp (hi.symm ▸ hw),⟨hp⟩⟩
      · have hW (i : Fin B.length) : B.vertexAt i ≠ w := fun h => hR ⟨i,h⟩
        obtain ⟨i,hi,hLabel⟩ := (mem_intervalShore B.vertexAt B.detourLabel a b w).mp hw
        exact ⟨i,hi,B.exists_approach_of_label hW M.subcubic hD hLabel.symm⟩
    obtain ⟨r,hr,⟨pr⟩⟩ := hReach
    have hs := M.splits_of_approaches hNo d pa pr haOrd (hApproach w r pr hMarkNe)
    obtain ⟨t,_⟩ := hOrigin
    apply hs t.1
    by_cases eq : a = r
    · subst r
      have hAll (d : Fin m × Bool) : InOpenCyclicArc a a (B.position d) := by
        simp only [InOpenCyclicArc,lt_irrefl,if_false]
        exact lt_or_gt_of_ne (haOrd d)
      exact propext ⟨fun _ => hAll _,fun _ => hAll _⟩
    · have hLt : a < r := lt_of_le_of_ne hr.1 eq
      have hNone (d : Fin m × Bool) : ¬ InOpenCyclicArc a r (B.position d) := by
        simp only [InOpenCyclicArc,if_pos hLt]
        intro h
        exact hFree d ⟨h.1.le,h.2.le.trans hr.2⟩
      exact propext ⟨fun h => (hNone _ h).elim,fun h => (hNone _ h).elim⟩
  have hOnly (e : Fin (m + 1) × Bool) (hd : M.owner (T' e) ∈ X) : e = (Fin.last m,d) := by
    obtain ⟨j,c⟩ := e
    refine Fin.lastCases (motive := fun j => M.owner (T' (j,c)) ∈ X →
      (j,c) = (Fin.last m,d)) ?_ ?_ j hd
    · by_cases hc : c = d
      · subst c
        exact fun _ => rfl
      · have hC : c = !d := by cases c <;> cases d <;> simp_all
        exact fun h => (hPartnerOut (by simpa [hC] using h)).elim
    · intro j hj
      have hj' : (M.owner ∘ initialPairs T') (j,c) ∈ X := hj
      have h := ((hRim _).mp ((B.terminalAt (j,c)).symm ▸ hj'))
      exact (hFree (j,c) h).elim
  exact B.detourShore_not_one_terminal hRich hCuts hab hEnds hExt
    (by obtain ⟨t,_⟩ := hOrigin; exact ⟨B.position t,hFree t⟩)
    (fun d e hd he => (hOnly d hd).trans (hOnly e he).symm)

/-- The origin can always be chosen at an old terminal. Thus the
newly marked endpoint lies on the perimeter of the original
(partial) boundary, whenever the two-cut invariant and distinctness do. -/
theorem last_end_on_perimeter
    (hm : 2 ≤ m) (d : Bool) (hNo : ¬ HasWeakTwoLinks G A T')
    (hInj : Function.Injective (M.owner ∘ T'))
    (hRich : TerminalRichTwoCuts M.H Finset.univ (M.owner ∘ T')) :
    ∃ i, M.boundary.vertexAt i = M.owner (T' (Fin.last m,d)) := by
  classical
  let old : Fin m × Bool := (⟨0,by omega⟩,false)
  let start := M.boundary.position old
  let N : PartialPairMinor G A T' := { M with boundary := M.boundary.rotate start }
  have hOrigin : ∃ t, (N.boundary.position t).val = 0 :=
    ⟨old,congrArg Fin.val (M.boundary.position_rotate_self old)⟩
  obtain ⟨i,hi⟩ := N.last_end_on_boundary hm d hNo hInj hRich
    (OrderedBoundary.two_le_boundary_card_of_twoConnected M.twoConnected) hOrigin
  exact ⟨CircleInterval.rotate start i,hi⟩

end PartialPairMinor
end Flow8.DevosSeed.LinkageObstruction
