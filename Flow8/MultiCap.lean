import Flow8.LightCap

namespace Flow8.SignedGraph
universe u

variable {V E P : Type u} (G : SignedGraph V E)

/-- One new port endpoint and negative loop per retained boundary edge. -/
def multiCap (atPort : P → V) : SignedGraph (V ⊕ P) (E ⊕ (P × Bool)) where
  vertex
    | .inl e, h => .inl (G.vertex e h)
    | .inr (p, false), false => .inl (atPort p)
    | .inr (p, false), true => .inr p
    | .inr (p, true), _ => .inr p
  outward
    | .inl e, h => G.outward e h
    | .inr _, _ => true

private def multiCap_embed (atPort : P → V) (A : Set E) (B : Set (E ⊕ (P × Bool)))
    (hkeep : ∀ e ∈ A, Sum.inl e ∈ B) :
    G.underlyingOn A →g (G.multiCap atPort).underlyingOn B where
  toFun := Sum.inl
  map_rel' := by
    rintro a b ⟨hn, e, he, i, h₀, h₁⟩
    exact ⟨fun h => hn (Sum.inl.inj h), .inl e, hkeep e he, i,
      congrArg Sum.inl h₀, congrArg Sum.inl h₁⟩

variable [Fintype V] [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq P]

/-- For the remaining-component cap, enough retained ports survive deletion:
    for an internal deletion this is the disjoint-routes argument, and for a
    port or loop deletion it is the existence of at least two retained ports. -/
theorem multiCap_admissible [Nontrivial P] (atPort : P → V)
    (hC : G.underlying.Connected)
    (hR : ∀ e v, ∃ p, (G.underlyingOn {d | d ≠ e}).Reachable v (atPort p)) :
    (G.multiCap atPort).FlowAdmissible := by
  classical
  let X := G.multiCap atPort
  apply X.admissible_of_unbalanced_deletions
  intro e v
  let B : Set (E ⊕ (P × Bool)) := {d | d ≠ e}
  have loop (p : P) (hp : Sum.inr (p, true) ∈ B) :
      (X.signedCover B).Reachable (.inr p,true) (.inr p,false) :=
    X.unbalanced_of_negative_loop B (.inr p) (.inr (p,true)) hp rfl rfl rfl
  have port (p : P) (hp : Sum.inr (p,false) ∈ B) :
      (X.underlyingOn B).Reachable (.inl (atPort p)) (.inr p) :=
    X.edge_reachable B (.inr (p,false)) hp false
  rcases e with e | ⟨q, b⟩
  · cases v with
    | inr p => exact loop p (by simp [B])
    | inl v =>
      let A : Set E := {d | d ≠ e}
      have keep : ∀ d ∈ A, Sum.inl d ∈ B := by simp [A, B]
      obtain ⟨p, hp⟩ := hR e v
      have hr := hp.map (G.multiCap_embed atPort A B keep)
      exact X.unbalanced_component B (hr.trans (port p (by simp [B]))) (loop p (by simp [B]))
  · obtain ⟨p, hp⟩ := exists_ne q
    have hLoop : Sum.inr (p, true) ∈ B := by simp [B, hp]
    have hPort : Sum.inr (p, false) ∈ B := by simp [B, hp]
    have keep : ∀ d ∈ (Set.univ : Set E), Sum.inl d ∈ B := by simp [B]
    have hl (v : V) : (X.signedCover B).Reachable (.inl v,true) (.inl v,false) := by
      have hr := ((G.connectedOn_univ hC).preconnected v (atPort p)).map
        (G.multiCap_embed atPort Set.univ B keep)
      exact X.unbalanced_component B (hr.trans (port p hPort)) (loop p hLoop)
    cases v with
    | inl v => exact hl v
    | inr r =>
      by_cases he : Sum.inr (r,true) ∈ B
      · exact loop r he
      · have hPort' : Sum.inr (r,false) ∈ B := by
          have hr : (r,true) = (q,b) := by simpa [B] using he
          have hb : b = true := (congrArg Prod.snd hr).symm
          simp [B,hb]
        exact X.unbalanced_component B (port r hPort').symm (hl (atPort r))

end Flow8.SignedGraph
