import Flow8.DevosSeed.Structure
import Flow8.DevosSeed.Shrubbery

/-! Odd signed circuits can be recovered from even supports in the
subcubic setting. This allows packing arguments to manipulate finite
sets of concrete edges without choosing starting points on cycles. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [DecidableEq V] (G : SignedGraph V E)

noncomputable def negCount (A : Finset E) : Nat := by
  classical
  exact (A.filter G.negative).card

def OddCircuitOn (A : Finset E) (X : Finset V) : Prop :=
  G.CircuitOn A X ∧ Odd (G.negCount A)

private theorem even_finset_sum {α : Type*} (X : Finset α) (f : α → Nat)
    (hf : ∀ a ∈ X, Even (f a)) : Even (∑ a ∈ X, f a) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih (fun a' ha' => hf a' (Finset.mem_insert_of_mem ha')))

theorem even_boundaryOn_of_even_support (A : Finset E) (X : Finset V)
    (hA : ∀ v, Even (G.subgraphDegree A v)) : Even (G.boundaryOn A X).card := by
  obtain ⟨k, hk⟩ := even_finset_sum X (G.subgraphDegree A) (fun v _ => hA v)
  rw [G.sum_subgraphDegree_eq_inside_boundary] at hk
  exact ⟨k - (G.edgesInside A X).card, by omega⟩

variable [Fintype E]

theorem negCount_switch_shore_mod_two (A : Finset E) (X : Finset V)
    (hA : ∀ v, Even (G.subgraphDegree A v)) :
    (G.switchBool (fun v => decide (v ∈ X))).negCount A % 2 = G.negCount A % 2 := by
  classical
  let G' := G.switchBool (fun v => decide (v ∈ X))
  let Aneg := A.filter G.negative
  let B := G.boundaryOn A X
  have hE : A.filter G'.negative = (Aneg \ B) ∪ (B \ Aneg) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Aneg, B,
      G.mem_boundaryOn]
    rw [G.negative_switch_shore X e]
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hDJ : Disjoint (Aneg \ B) (B \ Aneg) := by
    exact Finset.disjoint_left.mpr
      (fun e h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1)
  have hAeq := Finset.card_sdiff_add_card_inter Aneg B
  have hBeq := Finset.card_sdiff_add_card_inter B Aneg
  rw [Finset.inter_comm B Aneg] at hBeq
  obtain ⟨k, hk⟩ := G.even_boundaryOn_of_even_support A X hA
  change B.card = k + k at hk
  change (A.filter G'.negative).card % 2 = Aneg.card % 2
  rw [hE, Finset.card_union_of_disjoint hDJ]
  omega

/-- Switching cannot make an even edge selection with odd negative
count all positive. -/
theorem unbalanced_of_even_support_odd_neg [Fintype V] (A : Finset E)
    (hA : ∀ v, Even (G.subgraphDegree A v)) (hO : Odd (G.negCount A)) :
    ¬ G.BalancedOn A := by
  classical
  rintro ⟨s, hs, hp⟩
  let X := Finset.univ.filter fun v => s v = -1
  have hf : G.switchBool (fun v => decide (v ∈ X)) = G.switchBy s := by
    rw [G.switchBool_eq_switchBy]
    congr
    funext v
    rcases hs v with he | he <;> simp [X, he]
  have hNegSome := G.negCount_switch_shore_mod_two A X hA
  rw [hf] at hNegSome
  have hzero : (G.switchBy s).negCount A = 0 := by
    unfold negCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun e he hn => (G.compatible_iff_switchBy_positive s hs e).mp (hp e he) hn
  rw [hzero] at hNegSome
  obtain ⟨k, hk⟩ := hO
  omega

end Flow8.SignedGraph

namespace Flow8.SignedGraph

open scoped BigOperators
open SimpleGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : SignedGraph V E)

omit [Fintype E] in
/-- In a subcubic graph every odd-negative even support has an odd
connected component, which is a concrete signed circuit. -/
theorem exists_oddCircuit_of_even_support (A : Finset E)
    (hdeg : ∀ v, G.subgraphDegree A v ≤ 3)
    (hA : ∀ v, Even (G.subgraphDegree A v)) (hO : Odd (G.negCount A)) :
    ∃ C ⊆ A, ∃ X, G.OddCircuitOn C X := by
  classical
  let H := G.underlyingOn (↑A : Set E)
  let cc := H.ConnectedComponent
  letI : Fintype cc := Fintype.ofFinite _
  let own (v : V) : cc := H.connectedComponentMk v
  let X (c : cc) : Finset V := Finset.univ.filter (fun v => own v = c)
  let R (c : cc) : Finset E := G.edgesInside A (X c)
  have hx (c : cc) (v : V) : v ∈ X c ↔ own v = c := by simp [X]
  have heOwner (e : E) (he : e ∈ A) : own (G.vertex e false) = own (G.vertex e true) := by
    by_cases hn : G.vertex e false = G.vertex e true
    · rw [hn]
    · exact SimpleGraph.ConnectedComponent.sound
        (show H.Adj (G.vertex e false) (G.vertex e true) from ⟨hn, e, he, false, rfl, rfl⟩).reachable
  have hR (c : cc) (e : E) : e ∈ R c ↔ e ∈ A ∧ own (G.vertex e false) = c := by
    dsimp only [R]
    rw [G.mem_edgesInside, hx, hx]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · exact fun h => ⟨h.1, h.2, (heOwner e h.1).symm.trans h.2⟩
  have hSum : G.negCount A = ∑ c : cc, G.negCount (R c) := by
    let f := fun e : E => own (G.vertex e false)
    have hn (c : cc) : (A.filter G.negative).filter (fun e => f e = c) =
        (R c).filter G.negative := by
      ext e
      simp only [Finset.mem_filter, hR, f]
      tauto
    unfold negCount
    simp_rw [← hn]
    exact Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)
  have hOddComponent : ∃ c : cc, Odd (G.negCount (R c)) := by
    by_contra hn
    have hN (c : cc) : Even (G.negCount (R c)) := by
      apply Nat.not_odd_iff_even.mp
      exact fun hh => hn ⟨c, hh⟩
    obtain ⟨k, hk⟩ := even_finset_sum Finset.univ (fun c => G.negCount (R c)) (fun c _ => hN c)
    obtain ⟨l, hl⟩ := hO
    omega
  obtain ⟨c, hc⟩ := hOddComponent
  have hNonempty : (R c).Nonempty := by
    by_contra h
    have hz : R c = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have ho := hc
    simp [hz, negCount] at ho
  obtain ⟨e₀, he₀⟩ := hNonempty
  have h₀ : e₀ ∈ A := ((hR c e₀).mp he₀).1
  have hu₀ : own (G.vertex e₀ false) = c := ((hR c e₀).mp he₀).2
  refine ⟨R c, (fun e h => ((hR c e).mp h).1), X c, ?_, hc⟩
  have hInside : R c ⊆ G.edgesInside (R c) (X c) :=
    fun e he => G.mem_edgesInside.mpr ⟨he, (G.mem_edgesInside.mp he).2⟩
  refine ⟨⟨G.vertex e₀ false, (hx _ _).mpr hu₀⟩, hInside, ?_, ?_⟩
  · let ψ : c.toSimpleGraph →g (G.underlyingOn (↑(R c) : Set E)).induce (↑(X c) : Set V) :=
      { toFun := fun v => ⟨v.val, (hx _ _).mpr v.property⟩
        map_rel' := by
          intro u v h
          obtain ⟨hne, e, he, b, hu, hv⟩ := h
          refine ⟨hne, e, (hR c e).mpr ⟨he, ?_⟩, b, hu, hv⟩
          cases b
          · exact hu.symm ▸ u.property
          · change G.vertex e false = v.val at hv
            exact hv.symm ▸ v.property }
    apply c.connected_toSimpleGraph.map ψ
    intro v
    exact ⟨⟨v.val, (hx _ _).mp v.property⟩, Subtype.ext rfl⟩
  · intro v hv
    have hvC := (hx c v).mp hv
    have hDegEq : G.subgraphDegree (R c) v = G.subgraphDegree A v := by
      simp only [subgraphDegree, Finset.product_eq_sprod]
      congr 1
      ext ⟨e, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, hR]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · rintro ⟨he, hb⟩
        refine ⟨⟨he, ?_⟩, hb⟩
        change G.vertex e b = v at hb
        cases b
        · exact hb.symm ▸ hvC
        · exact (heOwner e he).trans (hb.symm ▸ hvC)
    have hPos : 0 < G.subgraphDegree A v := by
      have hw : H.Reachable v (G.vertex e₀ false) :=
        SimpleGraph.ConnectedComponent.exact (hvC.trans hu₀.symm)
      obtain ⟨p⟩ := hw
      cases p with
      | nil => exact G.incident_mem_subgraphDegree_pos h₀ false
      | cons adj _ =>
        obtain ⟨_, e, he, b, hb, _⟩ := adj
        exact hb ▸ G.incident_mem_subgraphDegree_pos he b
    obtain ⟨k, hk⟩ := hA v
    have hle := hdeg v
    omega

/-- Two edge-disjoint odd even supports give two edge-disjoint unbalanced
circuits. In a subcubic graph they are also vertex-disjoint. -/
theorem exists_disjoint_oddCircuits_of_even_supports (A B : Finset E)
    (hdeg : ∀ v, G.degree v ≤ 3) (hd : Disjoint A B)
    (hA : ∀ v, Even (G.subgraphDegree A v)) (hB : ∀ v, Even (G.subgraphDegree B v))
    (hOA : Odd (G.negCount A)) (hOB : Odd (G.negCount B)) :
    ∃ C D X Y, G.OddCircuitOn C X ∧ G.OddCircuitOn D Y ∧ Disjoint C D ∧ Disjoint X Y := by
  classical
  obtain ⟨C, hCsub, X, hC⟩ := G.exists_oddCircuit_of_even_support A
    (fun v => (G.subgraphDegree_le_degree A v).trans (hdeg v)) hA hOA
  obtain ⟨D, hDsub, Y, hD⟩ := G.exists_oddCircuit_of_even_support B
    (fun v => (G.subgraphDegree_le_degree B v).trans (hdeg v)) hB hOB
  have hcd := hd.mono hCsub hDsub
  refine ⟨C, D, X, Y, hC, hD, hcd, ?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have h := G.subgraphDegree_le_degree (C ∪ D) v
  rw [G.subgraphDegree_union hcd, hC.1.degree v hv, hD.1.degree v hw] at h
  have hl := hdeg v
  omega

end Flow8.SignedGraph
