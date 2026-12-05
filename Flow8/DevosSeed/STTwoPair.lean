import Flow8.DevosSeed.STPackageMinor
import Flow8.DevosSeed.STDivisionSubdivision
import Flow8.DevosSeed.STSphericalFace
import Flow8.DevosSeed.STOrderedFace
import Flow8.DevosSeed.LLZSubcubic

/-! The subcubic Seymour–Thomassen two-pair base theorem. First collapse
safe shores. Then replace the rural cells by their concrete star or
edge models, transfer to a spherical drawing, and take its common
face boundary. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph GraphMinor.Surface

universe u

theorem subcubicOrderedTwoPair : SubcubicOrderedTwoPair.{u} := by
  classical
  intro V E _ _ _ _ G A T hTwo hLoop hD hT hTD hNo
  have hBr := G.bridgelessOn_of_linkageTwoConnected hTwo
  let i₀ : Fin 2 × Bool := (0,false)
  let i₁ : Fin 2 × Bool := (0,true)
  have hUnequal : T i₀ ≠ T i₁ := fun h => Bool.false_ne_true (congrArg Prod.snd (hT h))
  have hOtherV (v : V) : ∃ w, v ≠ w := by
    by_cases h : v = T i₀
    · exact ⟨T i₁,fun h' => hUnequal (h.symm.trans h')⟩
    · exact ⟨T i₀,h⟩
  have hTD' (i : Fin 2 × Bool) : G.subgraphDegree A (T i) = 2 := by
    obtain ⟨y,hy⟩ := hOtherV (T i)
    exact (hTD i).antisymm (G.subgraphDegree_ge_two_of_connected_bridgeless hTwo.connected hBr hy)
  obtain ⟨M,hMin⟩ := G.exists_reduced_two_pair_candidate (by decide : 2 ≤ 2)
    hTwo hBr hD hLoop hT hTD' hNo
  let H := quotientBy G M.owner M.R
  let T' := M.owner ∘ T
  let A' : Finset ↥M.R := Finset.univ
  have hH : H.underlyingOn (↑A' : Set ↥M.R) = H.underlying := by
    ext x y
    simp [A',underlyingOn,underlying,Adj]
  let _ : Nonempty M.carrier := ⟨T' i₀⟩
  have hConn : (H.underlyingOn (↑A' : Set ↥M.R)).Connected := by
    rw [hH]
    exact ⟨M.two.connected⟩
  have hBr' : H.BridgelessOn A' := M.contraction.quotient_bridgeless G hBr
  have hLoop' : ∀ e ∈ A', H.vertex e false ≠ H.vertex e true := fun e _ => M.loopless e
  have hMax' (v : M.carrier) : H.subgraphDegree A' v ≤ 3 := by
    change H.subgraphDegree Finset.univ v ≤ 3
    rw [H.subgraphDegree_univ]
    exact M.degreeMax v
  have hTD'' (i : Fin 2 × Bool) : H.subgraphDegree A' (T' i) = 2 := by
    change H.subgraphDegree Finset.univ (T' i) = 2
    rw [H.subgraphDegree_univ]
    exact M.termDegree i
  have hNo' : ¬ HasWeakTwoLinks H A' T' := M.noLink G hNo
  let R : ReducedTwoPair H A' T' := ⟨hConn,hBr',hMax',hTD'',hLoop',hMin⟩
  obtain ⟨P,D,hD,hPD,hM⟩ := exists_disc_drawing_of_reduced_obstruction H M.termInj R hNo'
  obtain ⟨Δ,r,hr,hMr⟩ := H.exists_sphereFace_of_marked_planeDisc P hLoop' hD hPD T' hM
  have hSphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  obtain ⟨B⟩ := ST.orderedBoundary_of_cofacial_drawing Δ r hSphere hr hConn hBr' hMax'
    (by decide : 2 ≤ 2) T' M.termInj hMr hNo'
  have hCubic (v : M.carrier) (hv : ∀ i, T' i ≠ v) : H.degree v = 3 := by
    rw [← H.subgraphDegree_univ]
    exact H.cubic_of_unmarked_noContractibleMarkedShore (by decide : 2 ≤ 2)
      hConn hBr' hMax' M.termInj hTD'' hMin v hv
  exact ⟨M.toOrderedPairMinor G hCubic B⟩

end Flow8.DevosSeed.LinkageObstruction
