import Flow8.DevosSeed.LLZLocalFiberBoundary
import Flow8.DevosSeed.LLZFiberConnectivity

/-! The local degree-three fibre in Claim 6.6 is either a two-connected
local input with four labelled port vertices or the exceptional
two-vertex bridge with the original mark on its perimeter. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk
set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T}

namespace PartialPairMinor.LastExteriorArms

variable {d : Bool} (D : M.LastExteriorArms d)

theorem fiberShore_nonempty : D.fiberShore.Nonempty :=
  ⟨D.originalMark,(D.mem_fiberShore _).mpr rfl⟩

theorem fiberShore_proper (hInj : Function.Injective (M.owner ∘ T)) :
    D.fiberShore ≠ Finset.univ := by
  intro h
  have hMem : T (Fin.last m,!d) ∈ D.fiberShore := h.symm ▸ Finset.mem_univ _
  have h' := hInj ((D.mem_fiberShore _).mp hMem)
  have hb := congrArg Prod.snd h'
  cases d <;> contradiction

theorem card_fiberShore_eq_card_fiber :
    D.fiberShore.card = Fintype.card (OwnerFiber M.owner D.oldOwner) := by
  let equiv : ↥D.fiberShore ≃ OwnerFiber M.owner D.oldOwner :=
    { toFun := fun v => ⟨v.val,(D.mem_fiberShore _).mp v.property⟩
      invFun := fun v => ⟨v.val,(D.mem_fiberShore _).mpr v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr equiv
  rwa [Fintype.card_coe] at h

theorem connected_fiberShore (_h₃ : M.H.degree D.oldOwner = 3) :
    G.ConnectedOn (G.edgesInside A D.fiberShore) D.fiberShore := by
  apply G.connectedOn_of_reachable_inside D.fiberShore_nonempty
  · intro f hf
    have hh := (G.mem_edgesInside.mp hf).2
    exact G.mem_edgesInside.mpr ⟨hf,hh⟩
  · intro v hv w hw
    have hV := (D.mem_fiberShore _).mp hv
    have hW := (D.mem_fiberShore _).mp hw
    obtain ⟨p,hp⟩ := M.contraction.connectedFiber v w (hV.trans hW.symm)
    apply G.reachable_of_actualWalk _ p
    intro e he
    have hh (b : Bool) : G.vertex e b ∈ D.fiberShore :=
      (D.mem_fiberShore _).mpr
        ((M.contraction.fiber_walk_footprint p hp _ (p.end_mem_vertices_of_edge he b)).trans hV)
    exact G.mem_edgesInside.mpr ⟨(hp e he).1,hh false,hh true⟩

/-- The original marked cube quotient fibre dichotomy, using only the
explicit irreducibility of connected terminal-free three-edge shores. -/
theorem cubic_fiber_dichotomy (h₃ : M.H.degree D.oldOwner = 3)
    (hInj : Function.Injective (M.owner ∘ T))
    (hRich : TerminalRichTwoCuts G A T)
    (hCut : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 2 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    (hMark : G.subgraphDegree A D.originalMark = 2)
    (hIrred : ∀ X : Finset V, G.ConnectedOn (G.edgesInside A X) X →
      (∀ i, T i ∉ X) → (G.boundaryOn A X).card = 3 → X.card ≤ 1) :
    (G.BridgelessOn (G.fiberEdges M.contraction D.oldOwner) ∧
      4 ≤ Fintype.card (OwnerFiber M.owner D.oldOwner)) ∨
      (Fintype.card (OwnerFiber M.owner D.oldOwner) = 2 ∧
        D.localGraph.degree (⟨D.originalMark,rfl⟩ : OwnerFiber M.owner D.oldOwner) = 1 ∧
        (G.fiberEdges M.contraction D.oldOwner).card = 1) := by
  classical
  let S := D.fiberShore
  let a := D.originalMark
  have haS : a ∈ S := (D.mem_fiberShore _).mpr rfl
  have hS₃ : (G.boundaryOn A S).card = 3 := D.boundary_card_fiberShore h₃
  have hSprop := D.fiberShore_proper hInj
  have hOnly (j : Fin (m + 1) × Bool) (hj : T j ∈ S) : j = (Fin.last m,d) :=
    hInj ((D.mem_fiberShore _).mp hj)
  have hEq := D.fiberEdges_eq_inside_fiberShore h₃
  have hS₂ : 2 ≤ S.card := by
    by_contra hn
    have hP := Finset.card_pos.mpr (show S.Nonempty from ⟨a,haS⟩)
    have hOne : S.card = 1 := by omega
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hOne
    have he : a = v := Finset.mem_singleton.mp (hv ▸ haS)
    have hSa : S = ({a} : Finset V) := hv.trans (congrArg (fun w => ({w} : Finset V)) he.symm)
    have hh := G.boundaryOn_singleton_card_eq_of_no_loop A a hLoop
    change G.subgraphDegree A a = 2 at hMark
    rw [← hSa,hMark] at hh
    exact (by omega : False)
  by_cases hb : G.BridgelessOn (G.fiberEdges M.contraction D.oldOwner)
  · have hCard : 2 ≤ Fintype.card (OwnerFiber M.owner D.oldOwner) :=
      D.card_fiberShore_eq_card_fiber ▸ hS₂
    have hMin := G.fiberGraph_min_degree_two M.contraction D.oldOwner hLoop hb hCard
    have hi := D.localPair_injective_of_min_degree hMin hDeg hMark
    have hc := Fintype.card_le_of_injective D.localPairTerminals hi
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc
    exact Or.inl ⟨hb,by omega⟩
  · right
    unfold BridgelessOn at hb
    push Not at hb
    obtain ⟨e,he,hBr⟩ := hb
    have he' : e ∈ G.edgesInside A S := hEq ▸ he
    have hB : ¬ (G.underlyingOn (↑((G.edgesInside A S).erase e) : Set E)).Reachable
        (G.vertex e false) (G.vertex e true) := hEq ▸ hBr
    obtain ⟨P⟩ := G.exists_fiberBridgeSplit (D.connected_fiberShore h₃) he' hB
    have hp : P.left = {a} ∧ P.right.card = 1 ∨ P.right = {a} ∧ P.left.card = 1 := by
      rcases P.threeCut_marked_leaf G hRich hCut hSprop hS₃ (Fin.last m,d) hOnly with
        ⟨hL,hR,hNot⟩ | ⟨hR,hL,hNot⟩
      · have hUp := hIrred _ P.right_connected hNot hR
        have hLo := Finset.card_pos.mpr (show P.right.Nonempty from ⟨_,P.right_end⟩)
        exact Or.inl ⟨hL,by omega⟩
      · have hUp := hIrred _ P.left_connected hNot hL
        have hLo := Finset.card_pos.mpr (show P.left.Nonempty from ⟨_,P.left_end⟩)
        exact Or.inr ⟨hR,by omega⟩
    have hCL := Finset.card_union_of_disjoint P.disjoint
    rw [P.cover] at hCL
    have heA := (G.mem_edgesInside.mp he').1
    have hFin (hCard : S.card = 2) (hE : G.edgesInside A S = {e})
        (hEnds : G.vertex e false = a ∨ G.vertex e true = a) :
        Fintype.card (OwnerFiber M.owner D.oldOwner) = 2 ∧
        D.localGraph.degree (⟨D.originalMark,rfl⟩ : OwnerFiber M.owner D.oldOwner) = 1 ∧
        (G.fiberEdges M.contraction D.oldOwner).card = 1 := by
      refine ⟨D.card_fiberShore_eq_card_fiber ▸ hCard,?_,?_⟩
      · rw [G.fiberGraph_degree_eq_subgraphDegree,hEq,hE,G.single_subgraphDegree]
        rcases hEnds with hF | hT
        · have hNo : G.vertex e true ≠ a := fun h => hLoop e heA (hF.trans h.symm)
          simp [hF,hNo,a]
        · have hNo : G.vertex e false ≠ a := fun h => hLoop e heA (h.trans hT.symm)
          simp [hT,hNo,a]
      · rw [hEq,hE,Finset.card_singleton]
    rcases hp with ⟨hL,hR⟩ | ⟨hR,hL⟩
    · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hR
      apply hFin
      · rw [hL,Finset.card_singleton,hR] at hCL
        exact hCL
      · exact P.edges_eq_singleton_of_two_singletons G hLoop hL hv
      · exact Or.inl (Finset.mem_singleton.mp (hL ▸ P.left_end))
    · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hL
      apply hFin
      · rw [hR,Finset.card_singleton,hL] at hCL
        exact hCL
      · exact P.edges_eq_singleton_of_two_singletons G hLoop hv hR
      · exact Or.inr (Finset.mem_singleton.mp (hR ▸ P.right_end))

end PartialPairMinor.LastExteriorArms
end Flow8.DevosSeed.LinkageObstruction
