import Flow8.Factor
import Flow8.FactorKit.Model

namespace Flow8.FactorNetwork

open scoped BigOperators

variable {V E : Type*} (G : FactorNetwork V E)

/-- The distinguished edge copies of each original edge. -/
abbrev Copies := Σ e : E, Fin (G.mult e)

/-- A multigraph with one edge for each copy. -/
def copyGraph : MFFactor.MultiGraph V G.Copies := ⟨fun e => G.ends e.1⟩

/-- Loops and multiple edges do not affect the vertex components. -/
abbrev underlying : SimpleGraph V := G.copyGraph.simple

theorem underlying_adj {v w : V} :
    G.underlying.Adj v w ↔ v ≠ w ∧
      ∃ e : E, ∃ b : Bool, 0 < G.mult e ∧ G.ends e b = v ∧ G.ends e (!b) = w := by
  constructor
  · rintro ⟨hne, ⟨⟨e, i⟩, b⟩, hv, hw⟩
    exact ⟨hne, e, b, Nat.zero_lt_of_lt i.isLt, hv, hw⟩
  · rintro ⟨hne, e, b, hm, hv, hw⟩
    exact ⟨hne, ⟨⟨e, ⟨0, hm⟩⟩, b⟩, hv, hw⟩

variable [DecidableEq V]

/-- The graph induced on the vertices not lying in either removed shore. -/
abbrev rest (S T : Finset V) : SimpleGraph ↥(((S ∪ T : Finset V) : Set V)ᶜ) :=
  G.underlying.induce (((S ∪ T : Finset V) : Set V)ᶜ)

noncomputable instance restComponentFintype [Finite V] (S T : Finset V) :
    Fintype ((G.rest S T).ConnectedComponent) := Fintype.ofFinite _

noncomputable instance restComponentDecEq (S T : Finset V) :
    DecidableEq ((G.rest S T).ConnectedComponent) := Classical.decEq _

noncomputable def profile (S T : Finset V) (v : V) : Part ((G.rest S T).ConnectedComponent) :=
  if hs : v ∈ S then .inl false else
    if ht : v ∈ T then .inl true else .inr ((G.rest S T).connectedComponentMk ⟨v, by simp [hs, ht]⟩)

@[simp] theorem profile_false (S T : Finset V) (v : V) :
    G.profile S T v = .inl false ↔ v ∈ S := by
  by_cases hs : v ∈ S <;> by_cases ht : v ∈ T <;> simp [profile, hs, ht]

@[simp] theorem profile_true (S T : Finset V) (hST : Disjoint S T) (v : V) :
    G.profile S T v = .inl true ↔ v ∈ T := by
  by_cases hs : v ∈ S
  · have ht : v ∉ T := fun hv => Finset.disjoint_left.mp hST hs hv
    simp [profile, hs, ht]
  · by_cases ht : v ∈ T <;> simp [profile, hs, ht]

theorem profile_inr_iff (S T : Finset V) (v : V) (c : (G.rest S T).ConnectedComponent) :
    G.profile S T v = .inr c ↔ ∃ h : v ∉ (S ∪ T : Finset V), (G.rest S T).connectedComponentMk ⟨v,h⟩ = c := by
  unfold profile
  by_cases hs : v ∈ S <;> by_cases ht : v ∈ T <;> simp [hs, ht]

theorem profile_inr_of_reachable (S T : Finset V)
    {v w : ↥(((S ∪ T : Finset V) : Set V)ᶜ)} (h : (G.rest S T).Reachable v w)
    {c : (G.rest S T).ConnectedComponent} (hv : G.profile S T v = .inr c) :
    G.profile S T w = .inr c := by
  obtain ⟨hv', he⟩ := (G.profile_inr_iff S T v c).mp hv
  exact (G.profile_inr_iff S T w c).mpr ⟨w.2, (SimpleGraph.ConnectedComponent.sound h).symm.trans he⟩

theorem profile_inr_of_edge (S T : Finset V) {v w : V} (hw : w ∉ S ∪ T)
    {e : E} {b : Bool} (hm : 0 < G.mult e) (h0 : G.ends e b = v) (h1 : G.ends e (!b) = w)
    {c : (G.rest S T).ConnectedComponent} (hv : G.profile S T v = .inr c) :
    G.profile S T w = .inr c := by
  by_cases h : v = w
  · simpa [h] using hv
  obtain ⟨hv', he⟩ := (G.profile_inr_iff S T v c).mp hv
  exact G.profile_inr_of_reachable S T
    ((show (G.rest S T).Adj ⟨v,hv'⟩ ⟨w,hw⟩ from
      (G.underlying_adj).mpr ⟨h,e,b,hm,h0,h1⟩).reachable) hv

theorem profile_inr_isolated (S T : Finset V) {v w : V} {c : (G.rest S T).ConnectedComponent}
    (hv : G.profile S T v = .inr c) (hw : G.profile S T w = .inr c)
    (hne : ∀ e b, 0 < G.mult e → G.ends e b = v → G.ends e (!b) = v ∨ G.ends e (!b) ∈ S ∪ T) :
    w = v := by
  obtain ⟨hv', hv''⟩ := (G.profile_inr_iff S T v c).mp hv
  obtain ⟨hw', hw''⟩ := (G.profile_inr_iff S T w c).mp hw
  have hreach := SimpleGraph.ConnectedComponent.exact (hv''.trans hw''.symm)
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => rfl
  | @cons u x _ hx _ =>
    have h : G.underlying.Adj v x := hx
    obtain ⟨hneq, e, b, hm, he, he'⟩ := G.underlying_adj.mp h
    rcases hne e b hm he with h | h
    · exact False.elim (hneq (he'.symm.trans h).symm)
    · exact False.elim (x.2 (he' ▸ h))

end Flow8.FactorNetwork
