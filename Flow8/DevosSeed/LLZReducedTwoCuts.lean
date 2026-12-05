import Flow8.DevosSeed.LLZTwoCuts
import Flow8.DevosSeed.TwoPairReduced
import Flow8.DevosSeed.Claim4Cut
import Flow8.DevosSeed.ClaimThreeGeometry

/-! A reduced small-shore obstruction satisfies the two-cut terminal
invariant. Bridgelessness also makes such a shore connected, and an
unmarked singleton is excluded by contracting it with a neighbour. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem terminalRichTwoCuts_of_noContractibleMarkedShore
    {A : Finset E} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k) (hConn : G.ConnectedOn A Finset.univ)
    (hBr : G.BridgelessOn A) (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hInj : Function.Injective T) (hTdeg : ∀ i, G.subgraphDegree A (T i) = 2)
    (hReduce : G.NoContractibleMarkedShore A T) :
    TerminalRichTwoCuts G A T := by
  classical
  intro X hX hProper hCut
  by_cases hTwo : ∃ a b, a ≠ b ∧ T a ∈ X ∧ T b ∈ X
  · exact Or.inl hTwo
  have hXProper : X ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hProper⟩
  have hXC := G.connectedOn_inside_of_small_boundary hConn hBr hX hXProper (by rw [hCut]; decide)
  have hOne (a b : Fin k × Bool) (ha : T a ∈ X) (hb : T b ∈ X) : a = b := by
    by_contra h
    exact hTwo ⟨a,b,h,ha,hb⟩
  have hLe := hReduce X hXC (by rw [hCut]; decide) hOne (fun _ _ => hCut)
  have hPos := Finset.card_pos.mpr hX
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show X.card = 1 by omega)
  by_cases hmark : ∃ i, T i = v
  · obtain ⟨i,hi⟩ := hmark
    exact Or.inr ⟨i,hi.symm ▸ hv⟩
  exfalso
  subst X
  have hDv : G.subgraphDegree A v = 2 :=
    (G.boundaryOn_singleton_card_eq_of_no_loop A v hLoop).symm.trans hCut
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (G.boundaryOn A ({v} : Finset V)).card by omega)
  obtain ⟨bit,hbit⟩ := G.exists_crossIncidence hf
  let w := G.vertex f (!bit)
  have hvf : G.vertex f bit = v := Finset.mem_singleton.mp hbit.2.1
  have hwv : w ≠ v := fun h => hbit.2.2 (Finset.mem_singleton.mpr h)
  let Y : Finset V := {v,w}
  have hvY : v ∈ Y := Finset.mem_insert_self ..
  have hwY : w ∈ Y := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hVY : Y.card = 2 := by
    simp [Y,Finset.card_insert_of_notMem,hwv.symm]
  have hfY : f ∈ G.edgesInside A Y := G.mem_edgesInside.mpr ⟨hbit.1,by
    cases bit
    · exact ⟨hvf.symm ▸ hvY,hwY⟩
    · exact ⟨hwY,hvf.symm ▸ hvY⟩⟩
  have hYC : G.ConnectedOn (G.edgesInside A Y) Y := by
    let K := (G.underlyingOn (↑(G.edgesInside A Y) : Set E)).induce (↑Y : Set V)
    let a : ↥(↑Y : Set V) := ⟨v,hvY⟩
    let b : ↥(↑Y : Set V) := ⟨w,hwY⟩
    letI : Nonempty ↥(↑Y : Set V) := ⟨a⟩
    have hEdge : K.Adj a b := ⟨hwv.symm,f,hfY,bit,hvf,rfl⟩
    have hr (u : ↥(↑Y : Set V)) : K.Reachable a u := by
      rcases Finset.mem_insert.mp u.property with h | h
      · rw [show u = a from Subtype.ext h]
      · rw [show u = b from Subtype.ext (Finset.mem_singleton.mp h)]
        exact hEdge.reachable
    exact ⟨fun a b => (hr a).symm.trans (hr b)⟩
  have hYp : Y ⊂ Finset.univ := by
    apply (Finset.ssubset_iff_of_subset (Finset.subset_univ Y)).mpr
    let a : Fin k × Bool := (⟨0,by omega⟩,false)
    let b : Fin k × Bool := (⟨0,by omega⟩,true)
    have hab : T a ≠ T b := fun h => Bool.false_ne_true (congrArg Prod.snd (hInj h))
    by_cases h : T a = w
    · refine ⟨T b,Finset.mem_univ _,?_⟩
      intro hh
      rcases Finset.mem_insert.mp hh with hv' | hv'
      · exact hmark ⟨b,hv'⟩
      · exact hab (h.trans (Finset.mem_singleton.mp hv').symm)
    · refine ⟨T a,Finset.mem_univ _,?_⟩
      intro hh
      rcases Finset.mem_insert.mp hh with hv' | hv'
      · exact hmark ⟨a,hv'⟩
      · exact h (Finset.mem_singleton.mp hv')
  have hD := G.sum_subgraphDegree_eq_inside_boundary A Y
  change ∑ x ∈ ({v,w} : Finset V), G.subgraphDegree A x = _ at hD
  rw [Finset.sum_insert (by simp [hwv.symm]),Finset.sum_singleton,hDv] at hD
  have hI := Finset.card_pos.mpr (show (G.edgesInside A Y).Nonempty from ⟨f,hfY⟩)
  have hL := G.boundaryOn_card_pos_of_connectedOn A hConn ⟨v,hvY⟩ hYp
  have hN := G.boundaryOn_card_ne_one_of_bridgeless hBr Y
  have hE (i : Fin k × Bool) (hi : T i ∈ Y) : T i = w := by
    rcases Finset.mem_insert.mp hi with h | h
    · exact (hmark ⟨i,h⟩).elim
    · exact Finset.mem_singleton.mp h
  have hTop := hMax w
  have hLess := hReduce Y hYC (by omega)
    (fun a b ha hb => hInj ((hE a ha).trans (hE b hb).symm))
    (fun i hi => by
      have ht := hTdeg i
      rw [hE i hi] at ht
      omega)
  omega

end Flow8.SignedGraph
