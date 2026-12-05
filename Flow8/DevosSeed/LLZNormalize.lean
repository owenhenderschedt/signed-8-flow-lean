import Flow8.DevosSeed.InitialFibreRim
import Flow8.DevosSeed.LLZBridgeSubdivision

/-! Repeatedly expose a positive bridge of a contracted fibre. The
contracted support strictly decreases, so the process reaches
bridgeless fibres without losing the ordered signed-rim certificate. -/

namespace Flow8.SignedGraph.InitialFibreRim

open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {k : ℕ}

/-- Abstract the one-step move from the well-founded iteration. -/
def BridgeRestoreStep (G : SignedGraph V E) (A : Finset E) (k : ℕ) : Prop :=
  ∀ {B F : Finset E}, G.InitialFibreRim A B F k →
    ∀ e ∈ B, (¬ (G.underlyingOn (↑(B.erase e) : Set E)).Reachable
      (G.vertex e false) (G.vertex e true)) →
    Nonempty (G.InitialFibreRim A (B.erase e) (insert e F) k)

/-- The only transport needed at a one-step move is lifting the signed
rim and its attachment order through a positive edge subdivision. -/
def SubdivisionRimStep (G : SignedGraph V E) (k : ℕ) : Prop :=
  ∀ {B F : Finset E} {e : E},
    (G.supportQuotient B F).EdgeSubdivision (G.supportQuotient (B.erase e) (insert e F)) →
    ∀ D : SignedRim (G.supportQuotient B F) Finset.univ k, D.NonInterlacingAttachments →
    ∃ D' : SignedRim (G.supportQuotient (B.erase e) (insert e F)) Finset.univ k,
      D'.NonInterlacingAttachments

theorem bridgeRestoreStep_of_subdivision (hBr : G.BridgelessOn A)
    (hStep : SubdivisionRimStep G k) : BridgeRestoreStep G A k := by
  classical
  intro B F M e he hBridge
  obtain ⟨S⟩ := G.restoreBridgeSubdivision he M.cover M.disjoint M.proper_edges hBr hBridge
    M.quotient_subcubic (M.fibre_positive e he)
  obtain ⟨D,hD⟩ := hStep S M.layout M.nonInterlacing
  obtain ⟨hCover,hDisj⟩ := restoreBridgeCover he M.cover M.disjoint
  have hMax := (G.restored_bridge_subdivision_counts he M.cover M.disjoint M.proper_edges hBr hBridge
    M.quotient_subcubic).1
  exact ⟨{
    cover := hCover
    disjoint := hDisj
    proper_edges := G.refined_quotient_no_loops M.proper_edges hBridge
    fibre_positive := fun f hf => M.fibre_positive f (Finset.mem_erase.mp hf).2
    quotient_subcubic := hMax
    layout := D
    nonInterlacing := hD }⟩

def toPositiveFibreRim {B F : Finset E} (M : G.InitialFibreRim A B F k)
    (hBr : G.BridgelessOn B) : G.PositiveFibreRim A B F k where
  cover := M.cover
  disjoint := M.disjoint
  proper_edges := M.proper_edges
  fibre_bridgeless := hBr
  fibre_positive := M.fibre_positive
  quotient_subcubic := M.quotient_subcubic
  layout := M.layout

theorem normalize_of_step (hStep : BridgeRestoreStep G A k)
    {B F : Finset E} (M : G.InitialFibreRim A B F k) :
    ∃ B' F', ∃ N : G.PositiveFibreRim A B' F' k, N.layout.NonInterlacingAttachments := by
  classical
  let goal := ∃ B' F', ∃ N : G.PositiveFibreRim A B' F' k, N.layout.NonInterlacingAttachments
  have aux (n : ℕ) :
      ∀ B F : Finset E, B.card = n → G.InitialFibreRim A B F k → goal := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B F hCard M
      by_cases hBr : G.BridgelessOn B
      · exact ⟨B,F,M.toPositiveFibreRim hBr,M.nonInterlacing⟩
      · unfold BridgelessOn at hBr
        push Not at hBr
        obtain ⟨e,he,hBridge⟩ := hBr
        obtain ⟨M'⟩ := hStep M e he hBridge
        have hlt : (B.erase e).card < n := hCard ▸ Finset.card_erase_lt_of_mem he
        exact ih (B.erase e).card hlt (B.erase e) (insert e F) rfl M'
  exact aux B.card B F rfl M

end Flow8.SignedGraph.InitialFibreRim
