import Flow8.DevosSeed.LLZSplitFibre

/-! The two sides of a restored bridge have at least one old port each;
subcubicity forces one side to have exactly one old port. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

lemma refined_quotient_no_loops {B F : Finset E} {e : E}
    (hF : ∀ g ∈ F, G.supportComponentOf B (G.vertex g false) ≠ G.supportComponentOf B (G.vertex g true))
    (hB : ¬ (G.underlyingOn (↑(B.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true)) :
    ∀ g ∈ insert e F, G.supportComponentOf (B.erase e) (G.vertex g false) ≠
      G.supportComponentOf (B.erase e) (G.vertex g true) := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact fun h => hB (ConnectedComponent.exact h)
  · exact fun h => hF g hg (congrArg (G.forgetRestored B e) h)

lemma refined_unchanged_ports_of_other_fibre {B F : Finset E} {e : E} (he : e ∈ B)
    (x : V) (h₀ : G.supportComponentOf (B.erase e) x ≠ G.supportComponentOf (B.erase e) (G.vertex e false))
    (h₁ : G.supportComponentOf (B.erase e) x ≠ G.supportComponentOf (B.erase e) (G.vertex e true)) :
    G.quotientPorts (B.erase e) (insert e F) (G.supportComponentOf (B.erase e) x) =
      G.quotientPorts B F (G.supportComponentOf B x) := by
  ext d
  simp only [G.mem_quotientPorts,Finset.mem_insert]
  constructor
  · rintro ⟨hd | hd,hc⟩
    · rcases d with ⟨g,b⟩
      change g = e at hd
      subst g
      have hc : G.supportComponentOf (B.erase e) (G.vertex e b) = G.supportComponentOf (B.erase e) x := hc
      cases b
      · exact (h₀ hc.symm).elim
      · exact (h₁ hc.symm).elim
    · exact ⟨hd,congrArg (G.forgetRestored B e) hc⟩
  · rintro ⟨hd,hc⟩
    refine ⟨Or.inr hd,?_⟩
    have hc' := (G.component_old_eq_iff_split he (G.atVertex d) x).mp hc
    rcases hc' with h | ⟨_,h⟩ | ⟨_,h⟩
    · exact h
    · exact (h₁ h).elim
    · exact (h₀ h).elim

/-- Every split side has an old external port. A side without one would
give a singleton cut of the original bridgeless graph. -/
theorem nonzero_ports_after_restoring_bridge
    {A B F : Finset E} {e : E} (he : e ∈ B) (hA : B ∪ F = A) (hDis : Disjoint B F)
    (hF : ∀ g ∈ F, G.supportComponentOf B (G.vertex g false) ≠ G.supportComponentOf B (G.vertex g true))
    (hBr : G.BridgelessOn A)
    (hB : ¬ (G.underlyingOn (↑(B.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true))
    (c : Bool) :
    1 ≤ (G.quotientPorts (B.erase e) F (G.supportComponentOf (B.erase e) (G.vertex e c))).card := by
  classical
  let J := B.erase e
  let U := insert e F
  let k := G.supportComponentOf J (G.vertex e c)
  have heF : e ∉ F := fun hf => Finset.disjoint_left.mp hDis he hf
  have hN : G.supportComponentOf J (G.vertex e false) ≠ G.supportComponentOf J (G.vertex e true) :=
    fun h => hB (ConnectedComponent.exact h)
  have hCover : J ∪ U = A := by
    rw [← hA]
    ext f
    simp only [J,U,Finset.mem_union,Finset.mem_erase,Finset.mem_insert]
    by_cases h : f = e
    · subst f
      simp [he]
    · simp [h]
  have hs := G.insert_cut_edge_degree (J := J) heF hN c
  have hBound := G.card_boundary_eq_degree_of_fibre hCover (G.refined_quotient_no_loops hF hB) k
  have hNo := G.boundaryOn_card_ne_one_of_bridgeless hBr (G.supportFibre J k)
  change (G.supportQuotient J U).subgraphDegree Finset.univ k = (G.quotientPorts J F k).card + 1 at hs
  change 1 ≤ (G.quotientPorts J F k).card
  rw [hBound,hs] at hNo
  omega

/-- In a subcubic quotient, one or two old ports land on each side of
the restored bridge, and at least one side has only one port. -/
theorem restored_bridge_subdivision_counts
    {A B F : Finset E} {e : E} (he : e ∈ B) (hA : B ∪ F = A) (hDis : Disjoint B F)
    (hF : ∀ g ∈ F, G.supportComponentOf B (G.vertex g false) ≠ G.supportComponentOf B (G.vertex g true))
    (hBr : G.BridgelessOn A)
    (hB : ¬ (G.underlyingOn (↑(B.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true))
    (hMax : ∀ k, (G.supportQuotient B F).subgraphDegree Finset.univ k ≤ 3) :
    let J := B.erase e
    (∀ k, (G.supportQuotient J (insert e F)).subgraphDegree Finset.univ k ≤ 3) ∧
    ∃ (c : Bool) (d : Incidence E),
      G.quotientPorts J F (G.supportComponentOf J (G.vertex e c)) = {d} := by
  classical
  let J := B.erase e
  let a := G.supportComponentOf J (G.vertex e false)
  let b := G.supportComponentOf J (G.vertex e true)
  let P := G.quotientPorts J F a
  let R := G.quotientPorts J F b
  have heF : e ∉ F := fun hf => Finset.disjoint_left.mp hDis he hf
  have hab : a ≠ b := fun h => hB (ConnectedComponent.exact h)
  have hP : 1 ≤ P.card := G.nonzero_ports_after_restoring_bridge he hA hDis hF hBr hB false
  have hR : 1 ≤ R.card := G.nonzero_ports_after_restoring_bridge he hA hDis hF hBr hB true
  have hCard : P.card + R.card ≤ 3 := by
    have hSet : G.quotientPorts B F (G.supportComponentOf B (G.vertex e false)) = P ∪ R :=
      G.split_quotient_ports_union he
    rw [← Finset.card_union_of_disjoint (G.split_ports_disjoint (F := F) hab), ← hSet,
      G.quotientPorts_card B F]
    exact hMax _
  change (∀ k, (G.supportQuotient J (insert e F)).subgraphDegree Finset.univ k ≤ 3) ∧
    ∃ (c : Bool) (d : Incidence E), G.quotientPorts J F (G.supportComponentOf J (G.vertex e c)) = {d}
  constructor
  · intro k
    induction k using ConnectedComponent.ind with
    | h v =>
      change (G.supportQuotient J (insert e F)).subgraphDegree Finset.univ (G.supportComponentOf J v) ≤ 3
      by_cases h₀ : G.supportComponentOf J v = a
      · rw [h₀]
        have h : (G.supportQuotient J (insert e F)).subgraphDegree Finset.univ a = P.card + 1 :=
          G.insert_cut_edge_degree heF hab false
        rw [h]
        omega
      by_cases h₁ : G.supportComponentOf J v = b
      · rw [h₁]
        have h : (G.supportQuotient J (insert e F)).subgraphDegree Finset.univ b = R.card + 1 :=
          G.insert_cut_edge_degree heF hab true
        rw [h]
        omega
      rw [← G.quotientPorts_card J, G.refined_unchanged_ports_of_other_fibre he v h₀ h₁, G.quotientPorts_card]
      exact hMax _
  · by_cases h : P.card = 1
    · obtain ⟨d,hd⟩ := Finset.card_eq_one.mp h
      exact ⟨false,d,hd⟩
    · have h' : R.card = 1 := by omega
      obtain ⟨d,hd⟩ := Finset.card_eq_one.mp h'
      exact ⟨true,d,hd⟩

end Flow8.SignedGraph
