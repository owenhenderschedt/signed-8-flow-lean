import Flow8.RemainingSeed
import Flow8.MultiCap
import Flow8.Reduction

namespace Flow8.Remaining.Data

universe u
variable {R E H L : Type u} (A : Data R E H L)

/-- The core is normalized to use outward incidence at end zero. -/
def seedCore : SignedGraph R E where
  vertex := A.ends
  outward e b := !(A.positive e && b)

variable [Fintype R] [Fintype E] [Fintype H] [Fintype L] [DecidableEq R] [DecidableEq L]

/-- After deleting one internal edge, each component of the core retains
at least one nonheavy boundary port. If it retained no such port, the
cut-size hypothesis would force two heavy ports whose routes both use
the deleted edge. -/
theorem seed_reachable_port_after_delete [Nonempty L]
    (hc : A.IsLargeCut) (paths : A.Routes) (e : E) (v : R) :
    ∃ p, (A.seedCore.underlyingOn {d | d ≠ e}).Reachable v (A.seedPortAt p) := by
  classical
  by_contra hnone
  let Y (r : R) := (A.seedCore.underlyingOn {d | d ≠ e}).Reachable v r
  have hY (p : A.SeedPort) : ¬ Y (A.seedPortAt p) := fun hy => hnone ⟨p, hy⟩
  let l : L := Classical.choice ‹Nonempty L›
  have hlarge := hc Y ⟨v, .refl _⟩ ⟨A.lightAt l, hY (.inl l)⟩
  have hcross {f : E} {b : Bool} (h0 : Y (A.ends f b)) (h1 : ¬ Y (A.ends f (!b))) : f = e := by
    by_contra hn
    exact h1 (h0.trans (A.seedCore.edge_reachable {d | d ≠ e} f hn b))
  have hE : A.internalCutSize Y ≤ 1 := by
    have hs : Finset.univ.filter (Crosses A.ends Y) ⊆ ({e} : Finset E) := by
      intro f hf
      obtain ⟨b,h0,h1⟩ := (Finset.mem_filter.mp hf).2
      rw [Finset.mem_singleton]
      exact hcross (b := !b) h1 (by simpa using h0)
    simpa [internalCutSize] using Finset.card_le_card hs
  have hL : A.lightCount Y = 0 := by
    unfold lightCount
    rw [Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro l _
    exact hY (.inl l)
  have hF : A.fixedCount Y = 0 := by
    unfold fixedCount
    cases eq : A.fixedPort with
    | none => rfl
    | some b =>
      let p : A.FixedIndex := ⟨(), by simp [eq]⟩
      have he : A.seedPortAt (.inr p) = b.1 := by
        unfold seedPortAt
        exact congrArg (fun x => x.1) (Option.get_of_eq_some p.property eq)
      have hn : ¬ Y b.1 := he ▸ hY (.inr p)
      simp [hn]
  have uses (h : H) (hh : Y (A.heavyAt h)) : e ∈ (paths.path h).edges := by
    have hr := (paths.path h).findsCrossing (fun r => ¬ Y r)
      (fun h => h hh) (hY (.inl (paths.pair h)))
    obtain ⟨f,hf,b,h0,h1⟩ := hr
    have he := hcross (b := b) (Classical.not_not.mp h0) h1
    simpa [he] using hf
  have hH : A.heavyCount Y ≤ 1 := by
    unfold heavyCount
    apply Finset.card_le_one.mpr
    intro g hg h hh
    by_contra hn
    exact paths.disjoint hn (uses g (Finset.mem_filter.mp hg).2)
      (uses h (Finset.mem_filter.mp hh).2)
  omega

private def productSum (P : Type u) : (P × Bool) ≃ (P ⊕ P) where
  toFun x := if x.2 then .inr x.1 else .inl x.1
  invFun
    | .inl p => (p,false)
    | .inr p => (p,true)
  left_inv := by rintro ⟨p,b⟩; cases b <;> rfl
  right_inv := by rintro (p|p) <;> rfl

/-- The remaining-component seed graph is admissible under the corrected
hypotheses: at least two retained ports, and all nontrivial proper shores
have cut size at least three. -/
theorem seedGraph_admissible [Nonempty L] [Nontrivial A.SeedPort]
    (hconn : A.seedCore.underlying.Connected) (hc : A.IsLargeCut) (paths : A.Routes) :
    A.seedGraph.FlowAdmissible := by
  classical
  let G := A.seedCore.multiCap A.seedPortAt
  let eq := Equiv.sumCongr (Equiv.refl E) (productSum A.SeedPort)
  have hIso : G.reindex (Equiv.refl _) eq = A.seedGraph := by
    have ext {V E : Type u} (X Y : SignedGraph V E)
        (hv : X.vertex = Y.vertex) (ho : X.outward = Y.outward) : X = Y := by
      cases X
      cases Y
      cases hv
      cases ho
      rfl
    apply ext
    · funext e h
      rcases e with e | (p | p) <;> cases h <;> rfl
    · funext e h
      rcases e with e | (p | p) <;> cases h <;> rfl
  rw [← hIso, G.flowAdmissible_reindex_iff]
  exact A.seedCore.multiCap_admissible A.seedPortAt hconn (A.seed_reachable_port_after_delete hc paths)

end Flow8.Remaining.Data
