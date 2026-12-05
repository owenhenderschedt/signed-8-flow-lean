import Flow8.DevosSeed.LLZTwoSplice
import Flow8.DevosSeed.LLZFusedLocalDegree
import Flow8.DevosSeed.LLZSubcubic

/-! Assemble LLZ Claim 6.4 from its actual exterior routes, local
two-pair certificate, and the single-edge fibre variant. -/

namespace Flow8.DevosSeed.LinkageObstruction.PartialPairMinor

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}

namespace FusedExterior

variable {M : PartialPairMinor G A T} {j : Fin m} {c d : Bool} (D : M.FusedExterior j c d)

/-- A bridge-free fused fibre meets the exact loopless/subcubic
two-pair theorem, so it admits the score-increasing local splice. -/
theorem exists_better_of_bridgeless (hST : SubcubicOrderedTwoPair.{u})
    (hB : 2 ≤ M.boundary.length) (hx : D.origin = M.spliceOrigin hB)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hSub : ∀ v, G.subgraphDegree A v ≤ 3) (hT : Function.Injective T)
    (hTD : ∀ t, G.subgraphDegree A (T t) = 2)
    (hNo : ¬ HasWeakTwoLinks G A T)
    (hBr : G.BridgelessOn (G.fiberEdges M.contraction D.origin)) :
    ∃ N : PartialPairMinor G A T, M.score < N.score := by
  classical
  let W := OwnerFiber M.owner D.origin
  let J := ↥(G.fiberEdges M.contraction D.origin)
  let H := D.localGraph
  let a : W := ⟨T (Fin.last m,d),rfl⟩
  let b : W := ⟨T (j.castSucc,c),D.fused⟩
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Prod.fst (hT (congrArg (fun a : W => a.val) h))
    exact (Fin.castSucc_lt_last j).ne h'.symm
  let f : Fin 2 → W := fun p => if p = 0 then a else b
  have hf : Function.Injective f := by
    intro p q h
    fin_cases p <;> fin_cases q <;> simp_all [f]
  have hSize : 2 ≤ Fintype.card W := by
    simpa using Fintype.card_le_of_injective f hf
  have hMin := G.fiberGraph_min_degree_two M.contraction D.origin hLoop hBr hSize
  have hInj := D.localTerminals_injective_of_min_degree hMin hSub hT hTD
  have hSize' : 3 ≤ Fintype.card W := by
    have h' := Fintype.card_le_of_injective D.localTerminals hInj
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h'
    change 3 ≤ Fintype.card (OwnerFiber M.owner D.origin)
    omega
  have hConn : Linkage.TwoConnected (H.underlyingOn (↑(Finset.univ : Finset J) : Set J)) := by
    have he : H.underlyingOn (↑(Finset.univ : Finset J) : Set J) = H.underlying := by
      ext a b
      simp [SignedGraph.underlyingOn,SignedGraph.underlying,SignedGraph.Adj]
    rw [he]
    exact G.fiberGraph_twoConnected M.contraction D.origin hSub hBr hSize'
  have hSub' (u : W) : H.subgraphDegree Finset.univ u ≤ 3 := by
    rw [H.subgraphDegree_univ_structure]
    have hD := G.subgraphDegree_eq_fiberGraph_add_retained M.contraction D.origin u
    have hSup := hSub u.val
    change G.subgraphDegree A u.val = H.degree u + G.subgraphDegree M.retained u.val at hD
    omega
  have hTD' (p : Fin 2 × Bool) : H.subgraphDegree Finset.univ (D.localTerminals p) ≤ 2 := by
    rw [H.subgraphDegree_univ_structure]
    exact (D.localTerminals_degree_two_of_min_degree hMin hSub hTD p).le
  obtain ⟨K⟩ := hST W J H Finset.univ D.localTerminals hConn
    (fun e _ => G.fiberGraph_loopless M.contraction D.origin hLoop e)
    hSub' hInj hTD' (D.no_local_two_links hNo)
  have hShift (x : Fin M.vertexCount) (he : D.origin = x) :
      Nonempty (OrderedPairMinor (G.fiberGraph M.contraction x) Finset.univ
        (fun t => ⟨(D.localTerminals t).val,(D.localTerminals t).property.trans he⟩)) := by
    subst x
    exact ⟨K⟩
  obtain ⟨K'⟩ := hShift _ hx
  exact D.exists_better_of_local_minor hB hx hNo K'

end FusedExterior

/-- The one remaining small configuration for Claim 6.4: an actual
single-edge fibre whose two vertices are the two fused marks. -/
def FusedK2Improves (M : PartialPairMinor G A T) : Prop :=
  ∀ {j : Fin m} {c d : Bool} (D : M.FusedExterior j c d)
    (hB : 2 ≤ M.boundary.length), D.origin = M.spliceOrigin hB →
    (∃ e, G.fiberEdges M.contraction D.origin = {e} ∧
      D.fiberShore = {T (Fin.last m,d),T (j.castSucc,c)}) →
    ∃ N : PartialPairMinor G A T, M.score < N.score

/-- Claim 6.4, with only the single-edge splice supplied separately.
Every larger fused fibre is handled by the checked local two-pair lift. -/
theorem terminal_images_injective_of_fusedK2 (M : PartialPairMinor G A T)
    (hm : 2 ≤ m) (hST : SubcubicOrderedTwoPair.{u})
    (hTwo : Linkage.TwoConnected (G.underlyingOn (↑A : Set E)))
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hSub : ∀ v, G.subgraphDegree A v ≤ 3) (hT : Function.Injective T)
    (hTD : ∀ t, G.subgraphDegree A (T t) = 2)
    (hNo : ¬ HasWeakTwoLinks G A T)
    (hRich : TerminalRichTwoCuts G A T)
    (hLower : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.boundaryOn A S).card)
    (hMax : ∀ N : PartialPairMinor G A T, N.score ≤ M.score)
    (hSmall : ∀ N : PartialPairMinor G A T, N.FusedK2Improves) :
    Function.Injective (M.owner ∘ T) := by
  classical
  have hOld : Function.Injective (M.owner ∘ initialPairs T) := by
    intro a b h
    exact M.boundary.positionDistinct (M.boundary.vertexDistinct
      ((M.boundary.terminalAt a).trans (h.trans (M.boundary.terminalAt b).symm)))
  have hLast := M.last_pair_not_merged hm hNo
  have hSeparate (j : Fin m) (c d : Bool) :
      M.owner (T (j.castSucc,c)) ≠ M.owner (T (Fin.last m,d)) := by
    intro hFuse
    have hM₁ : M.owner (T (Fin.last m,!d)) ≠ M.owner (T (Fin.last m,d)) := by
      cases d
      · exact hLast.symm
      · exact hLast
    have hM₂ : M.owner (T (j.castSucc,!c)) ≠ M.owner (T (Fin.last m,d)) := by
      intro h
      have hh : (j,!c) = (j,c) := hOld
        (show (M.owner ∘ initialPairs T) (j,!c) = (M.owner ∘ initialPairs T) (j,c) from
          h.trans hFuse.symm)
      have ht := congrArg Prod.snd hh
      cases c <;> contradiction
    let start := M.boundary.position (j,c)
    let P := M.rotateBoundary start
    have hPscore : P.score = M.score := M.score_rotateBoundary start
    obtain ⟨D⟩ := P.exists_fused_exterior hTwo hT hFuse hM₁ hM₂
    have hB : 2 ≤ P.boundary.length := by
      have h' := Fintype.card_le_of_injective P.boundary.position P.boundary.positionDistinct
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h'
      omega
    have hx : D.origin = P.spliceOrigin hB := by
      change M.owner (T (Fin.last m,d)) =
        M.boundary.vertexAt (CircleInterval.rotate start ⟨0,by
          have := start.isLt
          omega⟩)
      rw [rotate_zero]
      exact hFuse.symm.trans (M.boundary.terminalAt (j,c)).symm
    by_cases hBr : G.BridgelessOn (G.fiberEdges P.contraction D.origin)
    · obtain ⟨N,hN⟩ := D.exists_better_of_bridgeless hST hB hx hLoop hSub hT hTD hNo hBr
      exact (not_lt_of_ge (hMax N)) (hPscore ▸ hN)
    · have hK2 := D.bridge_case_is_K2 hM₁ hLoop hRich hLower hBr
      obtain ⟨N,hN⟩ := hSmall P D hB hx hK2
      exact (not_lt_of_ge (hMax N)) (hPscore ▸ hN)
  have hClass (t : Fin (m + 1) × Bool) :
      (∃ a : Fin m × Bool, t = (a.1.castSucc,a.2)) ∨ ∃ b, t = (Fin.last m,b) := by
    obtain ⟨i,c⟩ := t
    exact Fin.lastCases (motive := fun i => (∃ a : Fin m × Bool, (i,c) = (a.1.castSucc,a.2)) ∨
      ∃ b, (i,c) = (Fin.last m,b))
      (Or.inr ⟨c,rfl⟩) (fun a => Or.inl ⟨(a,c),rfl⟩) i
  intro t u he
  rcases hClass t with ⟨a,rfl⟩ | ⟨c,rfl⟩ <;> rcases hClass u with ⟨b,rfl⟩ | ⟨d,rfl⟩
  · exact congrArg (fun a : Fin m × Bool => (a.1.castSucc,a.2)) (hOld he)
  · exact (hSeparate a.1 a.2 d he).elim
  · exact (hSeparate b.1 b.2 c he.symm).elim
  · cases c <;> cases d
    · rfl
    · exact (hLast he).elim
    · exact (hLast he.symm).elim
    · rfl

end Flow8.DevosSeed.LinkageObstruction.PartialPairMinor
