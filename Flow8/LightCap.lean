import Flow8.Charges
import Flow8.CutPieceSeed
import Flow8.Partition

namespace Flow8.SignedGraph

universe u
variable {V E : Type u} (G : SignedGraph V E)

lemma edge_reachable (A : Set E) (e : E) (he : e ∈ A) (i : Bool) :
    (G.underlyingOn A).Reachable (G.vertex e i) (G.vertex e (!i)) := by
  by_cases h : G.vertex e i = G.vertex e (!i)
  · rw [h]
  · exact (show (G.underlyingOn A).Adj _ _ from ⟨h, e, he, i, rfl, rfl⟩).reachable

variable [Fintype V] [Fintype E] [DecidableEq V]

lemma connectedOn_univ (hconn : G.underlying.Connected) :
    (G.underlyingOn Set.univ).Connected := by
  convert hconn using 1
  ext a b
  simp [underlyingOn, underlying, Adj]

/-- The cut definition of bridgelessness permits deleting any one edge. -/
lemma reachable_after_delete_of_no_single_cut (hconn : G.underlying.Connected)
    (hNo : ∀ S : Finset V, (G.boundary S).card ≠ 1) (e : E) (a b : V) :
    (G.underlyingOn {d | d ≠ e}).Reachable a b := by
  classical
  let A : Set E := {d | d ≠ e}
  let S : Finset V := Finset.univ.filter fun v => (G.underlyingOn A).Reachable a v
  have hS (v : V) : v ∈ S ↔ (G.underlyingOn A).Reachable a v := by simp [S]
  refine Classical.byContradiction fun hb => ?_
  have hbS : b ∉ S := fun h => hb ((hS b).mp h)
  have haS : a ∈ S := (hS a).mpr (SimpleGraph.Reachable.refl a)
  have hproper : S ≠ Finset.univ := fun z => hbS (z ▸ Finset.mem_univ b)
  have hp := G.boundary_card_pos_of_connected hconn ⟨a, haS⟩ hproper
  have hsub : G.boundary S ⊆ {e} := by
    intro f hf
    by_contra hne
    have hf' : f ∈ A := by simpa [A] using hne
    rw [G.mem_boundary_iff] at hf
    apply hf
    apply propext
    constructor
    · intro hl
      exact (hS _).mpr (((hS _).mp hl).trans (G.edge_reachable A f hf' false))
    · intro hr
      exact (hS _).mpr (((hS _).mp hr).trans (G.edge_reachable A f hf' true))
  have hu := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hu
  exact hNo S (by omega)

private def lightCap_embed_underlying (z : V) (A : Set E) (B : Set (E ⊕ Bool))
    (hkeep : ∀ e ∈ A, Sum.inl e ∈ B) :
    G.underlyingOn A →g (G.lightCap z).underlyingOn B where
  toFun := some
  map_rel' := by
    rintro a b ⟨hn, e, he, i, h₀, h₁⟩
    exact ⟨fun h => hn (Option.some.inj h), .inl e, hkeep e he, i,
      congrArg some h₀, congrArg some h₁⟩

private def lightCap_embed_cover (z : V) (A : Set E) (B : Set (E ⊕ Bool))
    (hkeep : ∀ e ∈ A, Sum.inl e ∈ B) :
    G.signedCover A →g (G.lightCap z).signedCover B where
  toFun p := (some p.1, p.2)
  map_rel' := by
    rintro ⟨a,j⟩ ⟨b,k⟩ ⟨hn, e, he, i, h₀, h₁,hc⟩
    refine ⟨fun h => ?_, .inl e, hkeep e he, i, congrArg some h₀, congrArg some h₁, hc⟩
    have hv := congrArg (fun p : Option V × Bool => p.1) h
    have hb := congrArg (fun p : Option V × Bool => p.2) h
    exact hn (Prod.ext (Option.some.inj hv) hb)

/-- The cut-piece seed cap is admissible: deleting an internal edge still
    leaves a route to the new negative loop. Deleting one of the cap edges
    leaves access to an unbalanced core, or to the surviving loop itself. -/
theorem lightCap_admissible (z : V) (hconn : G.underlying.Connected)
    (hNo : ∀ S : Finset V, (G.boundary S).card ≠ 1)
    (hUnbalanced : ¬ ∃ s, G.SwitchesPositive Finset.univ s) :
    (G.lightCap z).FlowAdmissible := by
  classical
  let X := G.lightCap z
  apply X.admissible_of_unbalanced_deletions
  intro e v
  let B : Set (E ⊕ Bool) := {d | d ≠ e}
  have fromLoop (hL : Sum.inr true ∈ B) :
      (X.signedCover B).Reachable (none,true) (none,false) :=
    X.unbalanced_of_negative_loop B none (.inr true) hL rfl rfl rfl
  have port (hP : Sum.inr false ∈ B) :
      (X.underlyingOn B).Reachable (some z) none :=
    X.edge_reachable B (.inr false) hP false
  rcases e with e | t
  · have hl : Sum.inr true ∈ B := by simp [B]
    have hp : Sum.inr false ∈ B := by simp [B]
    cases v with
    | none => exact fromLoop hl
    | some a =>
      let A : Set E := {d | d ≠ e}
      have keep : ∀ d ∈ A, Sum.inl d ∈ B := by simp [A, B]
      have hr := G.reachable_after_delete_of_no_single_cut hconn hNo e a z
      have hg := hr.map (G.lightCap_embed_underlying z A B keep)
      exact X.unbalanced_component B (hg.trans (port hp)) (fromLoop hl)
  · have keep : ∀ d ∈ (Set.univ : Set E), Sum.inl d ∈ B := by simp [B]
    have unbalanced (a : V) := (G.unbalanced_cover_of_not_switchesPositive hconn hUnbalanced a).map
      (G.lightCap_embed_cover z Set.univ B keep)
    cases v with
    | some a => exact unbalanced a
    | none =>
      cases t
      · exact fromLoop (by simp [B])
      · exact X.unbalanced_component B (port (by simp [B])).symm (unbalanced z)

end Flow8.SignedGraph
