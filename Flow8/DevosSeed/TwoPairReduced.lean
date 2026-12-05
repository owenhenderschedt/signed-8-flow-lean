import Flow8.DevosSeed.TwoPairPortalShore
import Flow8.Reduction

/-! Iterating the safe side reduction without dropping concrete edges.
A minimal quotient has no nontrivial contracting shore, exactly the
hypothesis consumed by the portal-bag reduction. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem quotientBy_id_underlying (A : Finset E) :
    (quotientBy G id A).underlying = G.underlyingOn (↑A : Set E) := by
  ext x y
  constructor
  · rintro ⟨hne,e,b,hx,hy⟩
    exact ⟨hne,e.val,e.property,b,hx,hy⟩
  · rintro ⟨hne,e,he,b,hx,hy⟩
    exact ⟨hne,⟨e,he⟩,b,hx,hy⟩

theorem quotientBy_id_degree (A : Finset E) (x : V) :
    (quotientBy G id A).degree x = G.subgraphDegree A x := by
  classical
  unfold degree subgraphDegree
  rw [Finset.product_eq_sprod]
  apply Finset.card_bij (fun (a : Incidence ↥A) _ => (a.1.val,a.2))
  · rintro ⟨e,b⟩ he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e.property,Finset.mem_univ _⟩,
      (Finset.mem_filter.mp he).2⟩
  · rintro ⟨e,b⟩ _ ⟨f,c⟩ _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : Incidence E => p.2) h)
  · rintro ⟨e,b⟩ he
    have hf := Finset.mem_filter.mp he
    refine ⟨(⟨e,(Finset.mem_product.mp hf.1).1⟩,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf.2⟩,rfl⟩

noncomputable def flattenRetainedEquiv {R : Finset E} (S : Finset (↥R)) :
    ↥S ≃ ↥(SupportContraction.flattenRetained S) := by
  classical
  let f (e : ↥S) : ↥(SupportContraction.flattenRetained S) :=
    ⟨e.val.val,(SupportContraction.mem_flattenRetained S e.val.val).mpr ⟨e.val,e.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro e g h
    have hE : e.val.val = g.val.val := congrArg
      (fun x : ↥(SupportContraction.flattenRetained S) => x.val) h
    exact Subtype.ext (Subtype.ext hE)
  · intro e
    obtain ⟨d,hd,h⟩ := (SupportContraction.mem_flattenRetained S e.val).mp e.property
    exact ⟨⟨d,hd⟩,Subtype.ext h⟩

private theorem pair_graph_fields_eq {X J : Type*} {H K : SignedGraph X J}
    (hV : H.vertex = K.vertex) (hO : H.outward = K.outward) : H = K := by
  cases H
  cases K
  simp_all

theorem quotientBy_flatten_edges {R : Finset E} {W U : Type*}
    (q : V → W) (r : W → U) (S : Finset (↥R)) :
    (quotientBy (quotientBy G q R) r S).reindex (Equiv.refl U) (flattenRetainedEquiv S) =
      quotientBy G (r ∘ q) (SupportContraction.flattenRetained S) := by
  classical
  have hide (j : ↥(SupportContraction.flattenRetained S)) :
      ((flattenRetainedEquiv S).symm j).val.val = j.val := by
    have h := congrArg Subtype.val ((flattenRetainedEquiv S).apply_symm_apply j)
    exact h
  have hV : ((quotientBy (quotientBy G q R) r S).reindex (Equiv.refl U)
          (flattenRetainedEquiv S)).vertex =
      (quotientBy G (r ∘ q) (SupportContraction.flattenRetained S)).vertex := by
    funext j b
    change r (q (G.vertex (((flattenRetainedEquiv S).symm j).val.val) b)) =
      r (q (G.vertex j.val b))
    rw [hide]
  have hO : ((quotientBy (quotientBy G q R) r S).reindex (Equiv.refl U)
          (flattenRetainedEquiv S)).outward =
      (quotientBy G (r ∘ q) (SupportContraction.flattenRetained S)).outward := by
    funext j b
    change G.outward (((flattenRetainedEquiv S).symm j).val.val) b = G.outward j.val b
    rw [hide]
  exact pair_graph_fields_eq hV hO

theorem underlying_reindex_edges {U F J : Type*} (H : SignedGraph U F) (e : F ≃ J) :
    (H.reindex (Equiv.refl U) e).underlying = H.underlying := by
  ext x y
  constructor
  · rintro ⟨hne,f,b,hx,hy⟩
    exact ⟨hne,e.symm f,b,hx,hy⟩
  · rintro ⟨hne,f,b,hx,hy⟩
    refine ⟨hne,e f,b,?_,?_⟩
    · simpa [reindex] using hx
    · simpa [reindex] using hy

/-- A finite quotient that has preserved the terminal and graph
parameters. Its no-link condition follows from liftability. -/
structure TwoPairCandidate (A : Finset E) {k : ℕ} (T : PairTerminals V k) where
  carrier : Type u
  [carrierFinite : Fintype carrier]
  [carrierEq : DecidableEq carrier]
  owner : V → carrier
  onto : Function.Surjective owner
  R : Finset E
  contraction : G.SupportContraction A owner R
  two : Flow8.DevosSeed.Linkage.TwoConnected (quotientBy G owner R).underlying
  degreeMax : ∀ v, (quotientBy G owner R).degree v ≤ 3
  loopless : ∀ e, (quotientBy G owner R).vertex e false ≠ (quotientBy G owner R).vertex e true
  termInj : Function.Injective (owner ∘ T)
  termDegree : ∀ i, (quotientBy G owner R).degree (owner (T i)) = 2

attribute [instance] TwoPairCandidate.carrierFinite TwoPairCandidate.carrierEq

theorem TwoPairCandidate.noLink
    {A : Finset E} {k : ℕ} {T : PairTerminals V k} (M : G.TwoPairCandidate A T)
    (hNo : ¬ HasWeakTwoLinks G A T) :
    ¬ HasWeakTwoLinks (quotientBy G M.owner M.R) Finset.univ (M.owner ∘ T) := by
  intro h
  let H := quotientBy G M.owner M.R
  apply hNo
  apply Flow8.DevosSeed.LinkageObstruction.SupportContraction.weakLinks_of_vertexDisjointTwoLinks G M.contraction
  exact vertexDisjointTwoLinks_of_weakLinks H M.termInj
    (fun v => (H.subgraphDegree_univ v).symm ▸ M.degreeMax v)
    (fun i => (H.subgraphDegree_univ _).symm ▸ (M.termDegree i).le) h

theorem TwoPairCandidate.exists_smaller
    {A : Finset E} {k : ℕ} {T : PairTerminals V k} (M : G.TwoPairCandidate A T)
    (hk : 2 ≤ k) (hBr : G.BridgelessOn A) (hNo : ¬ HasWeakTwoLinks G A T)
    (S : Finset M.carrier) (hSN : 2 ≤ S.card)
    (hS : (quotientBy G M.owner M.R).ConnectedOn
        ((quotientBy G M.owner M.R).edgesInside Finset.univ S) S)
    (hBound : ((quotientBy G M.owner M.R).boundaryOn Finset.univ S).card ≤ 3)
    (hAtMostOne : ∀ i j, M.owner (T i) ∈ S → M.owner (T j) ∈ S → i = j)
    (hCut : ∀ i, M.owner (T i) ∈ S →
      ((quotientBy G M.owner M.R).boundaryOn Finset.univ S).card = 2) :
    ∃ N : G.TwoPairCandidate A T, Fintype.card N.carrier < Fintype.card M.carrier := by
  classical
  let H := quotientBy G M.owner M.R
  let R₂ := H.shoreRetained Finset.univ S
  let r := collapseShore S
  let Q := quotientBy H r R₂
  have hConn : (H.underlyingOn (↑(Finset.univ : Finset (↥M.R)) : Set (↥M.R))).Connected := by
    have heq : H.underlyingOn (↑(Finset.univ : Finset (↥M.R)) : Set (↥M.R)) = H.underlying := by
      ext x y
      simp [underlyingOn,underlying,Adj]
    rw [heq]
    obtain ⟨z⟩ := (show Nonempty M.carrier from ⟨M.owner (T (⟨0,by omega⟩,false))⟩)
    letI : Nonempty M.carrier := ⟨z⟩
    exact ⟨M.two.connected⟩
  obtain ⟨hNew,hOnto,hLt,hTwo,hDeg,hInj,hTD,_⟩ :=
    H.contract_small_terminal_shore hk hS hSN hConn
      (M.contraction.quotient_bridgeless G hBr)
      (fun v => (H.subgraphDegree_univ v).symm ▸ M.degreeMax v)
      (fun e _ => M.loopless e) hBound hAtMostOne hCut M.termInj
      (fun i => (H.subgraphDegree_univ _).symm ▸ M.termDegree i) (M.noLink G hNo)
  let Q' := quotientBy G (r ∘ M.owner) (SupportContraction.flattenRetained R₂)
  let e := flattenRetainedEquiv R₂
  have hReindex : Q.reindex (Equiv.refl _) e = Q' := G.quotientBy_flatten_edges M.owner r R₂
  let N : G.TwoPairCandidate A T :=
    { carrier := Option (RightShore S)
      owner := r ∘ M.owner
      onto := hOnto.comp M.onto
      R := SupportContraction.flattenRetained R₂
      contraction := M.contraction.compose r rfl hNew
      two := by
        change Flow8.DevosSeed.Linkage.TwoConnected Q'.underlying
        rw [← hReindex,underlying_reindex_edges Q e]
        exact hTwo
      degreeMax := by
        intro v
        change Q'.degree v ≤ 3
        rw [← hReindex]
        have hDv := Q.degree_reindex (Equiv.refl _) e v
        change (Q.reindex (Equiv.refl _) e).degree v = Q.degree v at hDv
        exact hDv.symm ▸ hDeg v
      loopless := by
        intro d
        change Q'.vertex d false ≠ Q'.vertex d true
        rw [← hReindex]
        exact H.shore_quotient_loopless (S := S) (fun e _ => M.loopless e) (e.symm d)
      termInj := hInj
      termDegree := by
        intro i
        change Q'.degree (r (M.owner (T i))) = 2
        rw [← hReindex]
        have hDi := Q.degree_reindex (Equiv.refl _) e (r (M.owner (T i)))
        change (Q.reindex (Equiv.refl _) e).degree (r (M.owner (T i))) =
          Q.degree (r (M.owner (T i))) at hDi
        exact hDi.symm ▸ hTD i }
  exact ⟨N,hLt⟩

/-- A loopless subcubic two-connected obstruction contracts to one with
no further nontrivial safe small shore. -/
theorem exists_reduced_two_pair_candidate
    {A : Finset E} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k) (hTwo : Flow8.DevosSeed.Linkage.TwoConnected (G.underlyingOn (↑A : Set E)))
    (hBr : G.BridgelessOn A) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hLoopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hNo : ¬ HasWeakTwoLinks G A T) :
    ∃ M : G.TwoPairCandidate A T,
      (quotientBy G M.owner M.R).NoContractibleMarkedShore Finset.univ (M.owner ∘ T) := by
  classical
  let U : G.TwoPairCandidate A T :=
    { carrier := V
      owner := id
      onto := Function.surjective_id
      R := A
      contraction := ⟨Finset.Subset.refl A,fun _ he hn => (hn he).elim,
        fun a b h => by
          change a = b at h
          subst b
          exact ⟨.nil _,fun _ hn => (List.not_mem_nil hn).elim⟩⟩
      two := G.quotientBy_id_underlying A ▸ hTwo
      degreeMax := fun v => (G.quotientBy_id_degree A v).symm ▸ hD v
      loopless := fun e => hLoopless e.val e.property
      termInj := hT
      termDegree := fun i => (G.quotientBy_id_degree A (T i)).symm ▸ hTD i }
  let attainable (n : ℕ) := ∃ M : G.TwoPairCandidate A T, Fintype.card M.carrier = n
  have hex : ∃ n, attainable n := ⟨_,U,rfl⟩
  obtain ⟨M,hM⟩ := Nat.find_spec hex
  refine ⟨M,?_⟩
  intro S hS hBound hAtMostOne hCut
  by_contra hBig
  have hGe : 2 ≤ S.card := by omega
  obtain ⟨N,hLt⟩ := M.exists_smaller G hk hBr hNo S hGe hS hBound hAtMostOne hCut
  have hMin := Nat.find_min' hex (show attainable (Fintype.card N.carrier) from ⟨N,rfl⟩)
  omega

end Flow8.SignedGraph
