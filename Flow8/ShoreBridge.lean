import Flow8.TwoShore
import Flow8.Partition

namespace Flow8.TwoShore

open SignedGraph

variable {L R A B : Type*} [Fintype L] [Fintype A] [Fintype B]
  [DecidableEq L] [DecidableEq R] (X : TwoShore L R A B)

private def leftInclusion : L ↪ L ⊕ R := ⟨Sum.inl, Sum.inl_injective⟩

omit [Fintype L] [Fintype B] [DecidableEq R] in
private theorem boundary_cap_some_iff (flip : Bool) (S : Finset L) (e : A) :
    some e ∈ (cap X.left X.lport X.lout flip).boundary S ↔
      e ∈ X.left.boundary S := by
  simp only [SignedGraph.mem_boundary_iff, cap, Option.elim_some]

omit [Fintype L] [Fintype B] [DecidableEq R] in
private theorem boundary_cap_none_iff (flip : Bool) (S : Finset L) :
    none ∈ (cap X.left X.lport X.lout flip).boundary S ↔
      (X.lport false ∈ S) ≠ (X.lport true ∈ S) := by
  simp only [SignedGraph.mem_boundary_iff, cap, Option.elim_none]

private theorem boundary_compl_eq {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (G : SignedGraph P Q) (S : Finset P) : G.boundary Sᶜ = G.boundary S := by
  classical
  ext e
  simp only [SignedGraph.mem_boundary_iff, Finset.mem_compl]
  constructor
  · intro h h'
    exact h (congrArg Not h')
  · intro h h'
    apply h
    exact propext ⟨fun h0 => Classical.byContradiction (fun h1 => (Eq.mpr h' h1) h0),
      fun h1 => Classical.byContradiction (fun h0 => (Eq.mp h' h0) h1)⟩

private theorem no_single_boundary_avoiding_ports
    (hA : X.graph.FlowAdmissible) {s : L → ℤ}
    (hs : X.left.SwitchesPositive Finset.univ s) (S : Finset L)
    (ho : ∀ b, X.lport b ∉ S) (e : A) (he : X.left.boundary S = {e}) : False := by
  classical
  let U : Finset (L ⊕ R) := S.map leftInclusion
  have hL (v : L) : Sum.inl v ∈ U ↔ v ∈ S := by
    simp [U, leftInclusion]
  have hR (v : R) : Sum.inr v ∉ U := by
    simp [U, leftInclusion]
  let s' : L ⊕ R → ℤ := Sum.elim s (fun _ => 1)
  have hs' : X.graph.SwitchesPositive U s' := by
    constructor
    · rintro (v | v) hv
      · exact hs.1 _ (Finset.mem_univ v)
      · exact (hR v hv).elim
    · rintro (f | (f | f)) h0 h1
      · exact hs.2 f (Finset.mem_univ _) (Finset.mem_univ _)
      · exact (hR _ h0).elim
      · exact (hR _ h1).elim
  have hU : X.graph.boundary U = {Sum.inl e} := by
    ext f
    rw [X.graph.mem_boundary_iff]
    rcases f with f | (f | f)
    · have h : f ∈ X.left.boundary S ↔ f = e := by rw [he, Finset.mem_singleton]
      simp only [graph, hL, Finset.mem_singleton, Sum.inl.injEq]
      exact (X.left.mem_boundary_iff (S := S) (e := f)).symm.trans h
    · simp [graph, hR]
    · simp [graph, hL, hR, ho]
  exact X.graph.not_switch_positive_single hU hA ⟨s', hs'⟩

/-- Completing a connected balanced shore of a two-edge cut yields a bridgeless
ordinary graph after switching. If a one-edge cut of the completion existed,
both ports would lie on the same shore of that cut, and the opposite shore would
be a balanced side of a bridge in the original flow-admissible graph. -/
theorem cap_left_bridgeless
    (hc : X.left.underlying.Connected) (hA : X.graph.FlowAdmissible)
    {s : L → ℤ} (hs : X.left.SwitchesPositive Finset.univ s) (flip : Bool) :
    ∀ S : Finset L, ((cap X.left X.lport X.lout flip).boundary S).card ≠ 1 := by
  classical
  intro S h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  cases a with
  | none =>
      have hn : none ∈ (cap X.left X.lport X.lout flip).boundary S := by simp [ha]
      have hsep := (X.boundary_cap_none_iff flip S).mp hn
      have hnon : S.Nonempty := by
        by_contra h'
        have h'': S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h'
        simp [h''] at hsep
      have hprop : S ≠ Finset.univ := by
        intro heq
        simp [heq] at hsep
      have hp := X.left.boundary_card_pos_of_connected hc hnon hprop
      obtain ⟨e, he⟩ := Finset.card_pos.mp hp
      have hsome := (X.boundary_cap_some_iff flip S e).mpr he
      simp [ha] at hsome
  | some e =>
      have hn : none ∉ (cap X.left X.lport X.lout flip).boundary S := by simp [ha]
      have hp : (X.lport false ∈ S) = (X.lport true ∈ S) := by
        simpa only [X.boundary_cap_none_iff, not_not] using hn
      have hcut : X.left.boundary S = {e} := by
        ext f
        rw [← X.boundary_cap_some_iff flip S, ha]
        simp
      by_cases h₀ : X.lport false ∈ S
      · have h₁ : X.lport true ∈ S := hp ▸ h₀
        have hno (b : Bool) : X.lport b ∉ Sᶜ := by cases b <;> simp [h₀, h₁]
        exact X.no_single_boundary_avoiding_ports hA hs Sᶜ hno e
          ((boundary_compl_eq X.left S).trans hcut)
      · have h₁ : X.lport true ∉ S := hp ▸ h₀
        have hno (b : Bool) : X.lport b ∉ S := by cases b <;> assumption
        exact X.no_single_boundary_avoiding_ports hA hs S hno e hcut

end Flow8.TwoShore

namespace Flow8.TwoShore

open SignedGraph

variable {L R A B : Type*} [DecidableEq L] [DecidableEq R] [Fintype A] [Fintype B]
  (X : TwoShore L R A B)

private def rightCapEnds : Incidence (Option B) ↪ Incidence (A ⊕ (B ⊕ Bool)) where
  toFun
    | (none, b) => (.inr (.inr b), true)
    | (some e, b) => (.inr (.inl e), b)
  inj' := by
    rintro ⟨e, b⟩ ⟨f, c⟩ h
    cases e <;> cases f <;> simp_all

theorem degree_cap_right (flip : Bool) (v : R) :
    (cap X.right X.rport X.rout flip).degree v = X.graph.degree (.inr v) := by
  classical
  let T := Finset.univ.filter fun d : Incidence (Option B) =>
    (cap X.right X.rport X.rout flip).atVertex d = v
  have hEq :
      T.map rightCapEnds = Finset.univ.filter fun d : Incidence (A ⊕ (B ⊕ Bool)) =>
        X.graph.atVertex d = .inr v := by
    ext d
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, b⟩, he, rfl⟩
      cases e with
      | none =>
        change X.rport b = v at he
        change Sum.inr (X.rport b) = Sum.inr v
        exact congrArg Sum.inr he
      | some e =>
        change X.right.vertex e b = v at he
        change Sum.inr (X.right.vertex e b) = Sum.inr v
        exact congrArg Sum.inr he
    · rintro h
      rcases d with ⟨e, b⟩
      rcases e with e | (e | e)
      · simp [atVertex, graph] at h
      · refine ⟨(some e, b), ?_, rfl⟩
        simpa [atVertex, graph, cap] using h
      · cases b
        · simp [atVertex, graph] at h
        · refine ⟨(none, e), ?_, rfl⟩
          simpa [atVertex, graph, cap] using h
  change T.card = _
  unfold degree
  rw [← hEq, Finset.card_map]

theorem cubic_cap_right (h : X.graph.Cubic) (flip : Bool) :
    (cap X.right X.rport X.rout flip).Cubic := by
  intro v
  rw [X.degree_cap_right]
  exact h (.inr v)

private def leftCapEnds : Incidence (Option A) ↪ Incidence (A ⊕ (B ⊕ Bool)) where
  toFun
    | (none, b) => (.inr (.inr b), false)
    | (some e, b) => (.inl e, b)
  inj' := by
    rintro ⟨e, b⟩ ⟨f, c⟩ h
    cases e <;> cases f <;> simp_all

theorem degree_cap_left (flip : Bool) (v : L) :
    (cap X.left X.lport X.lout flip).degree v = X.graph.degree (.inl v) := by
  classical
  let T := Finset.univ.filter fun d : Incidence (Option A) =>
    (cap X.left X.lport X.lout flip).atVertex d = v
  have hEq :
      T.map leftCapEnds = Finset.univ.filter fun d : Incidence (A ⊕ (B ⊕ Bool)) =>
        X.graph.atVertex d = .inl v := by
    ext d
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, b⟩, he, rfl⟩
      cases e with
      | none =>
        change X.lport b = v at he
        change Sum.inl (X.lport b) = Sum.inl v
        exact congrArg Sum.inl he
      | some e =>
        change X.left.vertex e b = v at he
        change Sum.inl (X.left.vertex e b) = Sum.inl v
        exact congrArg Sum.inl he
    · rintro h
      rcases d with ⟨e, b⟩
      rcases e with e | (e | e)
      · refine ⟨(some e, b), ?_, rfl⟩
        simpa [atVertex, graph, cap] using h
      · simp [atVertex, graph] at h
      · cases b
        · refine ⟨(none, e), ?_, rfl⟩
          simpa [atVertex, graph, cap] using h
        · simp [atVertex, graph] at h
  change T.card = _
  unfold degree
  rw [← hEq, Finset.card_map]

theorem degree_cap_coincident {L A : Type*} [DecidableEq L] [Fintype A]
    (G : SignedGraph L A) (p : Bool → L) (o : Bool → Bool) (flip : Bool)
    (v : L) (h₀ : p false = v) (h₁ : p true = v) :
    (cap G p o flip).degree v = G.degree v + 2 := by
  classical
  unfold degree
  erw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Fintype.sum_bool, atVertex, cap,
    Option.elim_none, Option.elim_some, h₀, h₁, ↓reduceIte]
  exact Nat.add_comm 2 _

theorem cap_left_switchesPositive [Fintype L] (hA : X.graph.FlowAdmissible)
    {s : L → ℤ} (hs : X.left.SwitchesPositive Finset.univ s) (flip : Bool)
    (hrel : ∀ f, X.graph.IsFlow f → f (.inr (.inr true)) =
      flipSign flip (f (.inr (.inr false)))) :
    (cap X.left X.lport X.lout flip).SwitchesPositive Finset.univ s := by
  classical
  obtain ⟨f, hf, hne⟩ := hA
  let a : A → ℤ := fun e => f (.inl e)
  let b : B → ℤ := fun e => f (.inr (.inl e))
  let t : ℤ := f (.inr (.inr false))
  let p : Bool → ℤ := fun h => if h then flipSign flip t else t
  have hjoin : joinValues a b p = f := by
    funext e
    rcases e with e | (e | e)
    · rfl
    · rfl
    · cases e
      · rfl
      · exact (hrel f hf).symm
  let K := cap X.left X.lport X.lout flip
  let x := capValues a t
  have hcapflow : K.IsFlow x := by
    intro v
    change (cap X.left X.lport X.lout flip).net (capValues a t) v = 0
    rw [net_cap, ← X.net_graph_left a b p v, hjoin]
    exact hf (.inl v)
  have hsum : (∑ e, K.shoreCoeff Finset.univ s e * x e) = 0 := by
    rw [← K.sum_net_eq_sum_shoreCoeff]
    apply Finset.sum_eq_zero
    intro v _
    rw [hcapflow v, mul_zero]
  have hleft (e : A) : K.shoreCoeff Finset.univ s (some e) = 0 := by
    simpa [shoreCoeff, K, cap, sign] using hs.2 e (Finset.mem_univ _) (Finset.mem_univ _)
  rw [Fintype.sum_option] at hsum
  simp [hleft, x, capValues] at hsum
  have hnone : K.shoreCoeff Finset.univ s none = 0 :=
    hsum.resolve_right (hne (.inr (.inr false)))
  refine ⟨hs.1, ?_⟩
  rintro (e | e) _ _
  · simpa [shoreCoeff] using hnone
  · simpa [shoreCoeff] using hleft e

end Flow8.TwoShore
