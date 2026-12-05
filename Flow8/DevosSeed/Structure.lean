import Flow8.BalancedReduction
import Flow8.ActualPaths
import Mathlib.Data.Nat.Find

/-! Basic finite multigraph geometry for the structural part of the
DeVos–Li–Lu–Luo–Zhang–Zhang argument. In particular a minimum signature has
positive edges spanning each component, and in a loopless subcubic graph its
negative edges form a matching. -/

namespace Flow8.SignedGraph

variable {V E : Type*} (G : SignedGraph V E)

/-- A switching described directly by bits instead of signs. -/
def switchBool (f : V → Bool) : SignedGraph V E where
  vertex := G.vertex
  outward e b := Bool.xor (G.outward e b) (f (G.vertex e b))

theorem switchBool_comp (f g : V → Bool) :
    (G.switchBool f).switchBool g = G.switchBool (fun v => Bool.xor (f v) (g v)) := by
  rcases G with ⟨vertex, outward⟩
  simp only [switchBool, SignedGraph.mk.injEq, true_and]
  funext e b
  cases f (vertex e b) <;> cases g (vertex e b) <;> cases outward e b <;> rfl

theorem switchBool_false : G.switchBool (fun _ => false) = G := by
  rcases G with ⟨vertex, outward⟩
  simp [switchBool]

theorem switchBool_vertex (f : V → Bool) :
    (G.switchBool f).vertex = G.vertex := rfl

theorem switchBool_eq_switchBy (f : V → Bool) :
    G.switchBool f = G.switchBy (fun v => if f v then -1 else 1) := by
  rcases G with ⟨vertex, outward⟩
  simp only [switchBool, switchBy, SignedGraph.mk.injEq, true_and]
  funext e b
  cases f (vertex e b) <;> cases outward e b <;> rfl

variable [Fintype E]

noncomputable def negEdges : Finset E := by
  classical
  exact Finset.univ.filter G.negative

@[simp] theorem mem_negEdges (e : E) : e ∈ G.negEdges ↔ G.negative e := by
  classical
  simp [negEdges]

/-- The present signature uses the fewest negative edges in its switching class. -/
def IsMinimumSignature : Prop :=
  ∀ f : V → Bool, G.negEdges.card ≤ (G.switchBool f).negEdges.card

theorem exists_minimum_signature : ∃ f : V → Bool, (G.switchBool f).IsMinimumSignature := by
  classical
  let attainable (n : Nat) := ∃ f : V → Bool, (G.switchBool f).negEdges.card = n
  have hex : ∃ n, attainable n := ⟨_, fun _ => false, rfl⟩
  let n := Nat.find hex
  obtain ⟨f, hf⟩ := Nat.find_spec hex
  refine ⟨f, ?_⟩
  intro t
  rw [G.switchBool_comp, hf]
  exact Nat.find_min' hex ⟨_, rfl⟩

variable [DecidableEq V]

/-- Switching a shore toggles the signs of precisely its boundary edges. -/
theorem negative_switch_shore (S : Finset V) (e : E) :
    (G.switchBool (fun v => decide (v ∈ S))).negative e ↔
      ((G.negative e ∧ e ∉ G.boundary S) ∨ (¬ G.negative e ∧ e ∈ G.boundary S)) := by
  classical
  unfold negative boundary
  by_cases h₀ : G.vertex e false ∈ S <;> by_cases h₁ : G.vertex e true ∈ S <;>
    cases hb₀ : G.outward e false <;> cases hb₁ : G.outward e true <;>
    simp [switchBool, h₀, h₁, hb₀, hb₁]

/-- In a minimum signature every cut has at least as many positive edges
as negative edges, counting multiedges individually. -/
theorem minimumSignature_cut_balance [DecidableEq E] (hm : G.IsMinimumSignature) (S : Finset V) :
    (G.negEdges ∩ G.boundary S).card ≤ (G.boundary S \ G.negEdges).card := by
  classical
  let Z := G.negEdges
  let B := G.boundary S
  have hEq :
      (G.switchBool (fun v => decide (v ∈ S))).negEdges = (Z \ B) ∪ (B \ Z) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff, Z, B, SignedGraph.mem_negEdges]
    rw [G.negative_switch_shore S e]
    exact ⟨Or.imp id And.symm, Or.imp id And.symm⟩
  have hd : Disjoint (Z \ B) (B \ Z) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have h₁ := hm (fun v => decide (v ∈ S))
  change Z.card ≤ (G.switchBool (fun v => decide (v ∈ S))).negEdges.card at h₁
  rw [hEq, Finset.card_union_of_disjoint hd] at h₁
  have h₂ : (Z \ B).card + (Z ∩ B).card = Z.card := Finset.card_sdiff_add_card_inter _ _
  change (Z ∩ B).card ≤ (B \ Z).card
  omega

theorem exists_positive_of_nonempty_cut (hm : G.IsMinimumSignature) {S : Finset V}
    (hs : (G.boundary S).Nonempty) : ∃ e ∈ G.boundary S, ¬ G.negative e := by
  classical
  by_contra hn
  have hneg : G.boundary S ⊆ G.negEdges := by
    intro e he
    apply (G.mem_negEdges e).mpr
    by_contra hne
    exact hn ⟨e, he, hne⟩
  have h0 : G.boundary S \ G.negEdges = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hneg
  have hI : G.negEdges ∩ G.boundary S = G.boundary S := Finset.inter_eq_right.mpr hneg
  have h := G.minimumSignature_cut_balance hm S
  rw [h0, hI, Finset.card_empty] at h
  exact (Nat.not_lt_of_ge h) (Finset.card_pos.mpr hs)

theorem minimumSignature_cut_neg_le_half [DecidableEq E]
    (hm : G.IsMinimumSignature) (S : Finset V) :
    2 * (G.negEdges ∩ G.boundary S).card ≤ (G.boundary S).card := by
  have h := G.minimumSignature_cut_balance hm S
  have he := Finset.card_sdiff_add_card_inter (G.boundary S) G.negEdges
  rw [Finset.inter_comm] at he
  omega

/-- A one-edge cut of the positive core must be complemented by exactly
one negative edge when the original graph has no one-edge cut. -/
theorem minimumSignature_positive_bridge_twoCut [DecidableEq E]
    (hm : G.IsMinimumSignature) (X : Finset V) (hBound : 2 ≤ (G.boundary X).card)
    (hPos : (G.boundary X \ G.negEdges).card = 1) :
    (G.boundary X).card = 2 ∧ (G.negEdges ∩ G.boundary X).card = 1 := by
  have h := G.minimumSignature_cut_balance hm X
  have he := Finset.card_sdiff_add_card_inter (G.boundary X) G.negEdges
  rw [Finset.inter_comm] at he
  omega

/-- The positive edges of a minimum signature keep the graph connected. -/
theorem positive_core_connected [Fintype V] (hm : G.IsMinimumSignature)
    (hc : G.underlying.Connected) :
    (G.restrictEdges (fun e => ¬ G.negative e)).underlying.Connected := by
  classical
  let H := G.restrictEdges (fun e => ¬ G.negative e)
  refine { preconnected := ?_, nonempty := hc.nonempty }
  intro u v
  by_contra huv
  let S := Finset.univ.filter (fun w => H.underlying.Reachable u w)
  have hS (w : V) : w ∈ S ↔ H.underlying.Reachable u w := by simp [S]
  have hU : S.Nonempty := ⟨u, (hS u).mpr SimpleGraph.Reachable.rfl⟩
  have hP : S ≠ Finset.univ := by
    intro h
    exact huv ((hS v).mp (by simp [h]))
  have hB := G.boundary_card_pos_of_connected hc hU hP
  obtain ⟨e, he, hep⟩ := G.exists_positive_of_nonempty_cut hm (Finset.card_pos.mp hB)
  have hne : G.vertex e false ≠ G.vertex e true := by
    intro h
    simp [boundary, h] at he
  have hadj : H.underlying.Adj (G.vertex e false) (G.vertex e true) :=
    ⟨hne, ⟨e, hep⟩, false, rfl, rfl⟩
  have heq : (G.vertex e false ∈ S) = (G.vertex e true ∈ S) := by
    apply propext
    rw [hS, hS]
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  exact (by simpa only [boundary, Finset.mem_univ, Finset.mem_filter, true_and] using he :
    (G.vertex e false ∈ S) ≠ (G.vertex e true ∈ S)) heq

end Flow8.SignedGraph

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

omit [Fintype E] in
lemma subgraphDegree_mono_structure {A B : Finset E} (h : A ⊆ B) (v : V) :
    G.subgraphDegree A v ≤ G.subgraphDegree B v := by
  classical
  unfold subgraphDegree
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hp, hv⟩ := Finset.mem_filter.mp ha
  obtain ⟨he, hb⟩ := Finset.mem_product.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h he, hb⟩, hv⟩

@[simp] lemma subgraphDegree_univ_structure (v : V) :
    G.subgraphDegree Finset.univ v = G.degree v := by
  rfl

lemma subgraphDegree_le_degree (A : Finset E) (v : V) :
    G.subgraphDegree A v ≤ G.degree v := by
  rw [← G.subgraphDegree_univ_structure v]
  exact G.subgraphDegree_mono_structure (Finset.subset_univ _) v

omit [Fintype E] in
lemma incident_mem_subgraphDegree_pos {A : Finset E} {e : E} (he : e ∈ A) (b : Bool) :
    0 < G.subgraphDegree A (G.vertex e b) := by
  classical
  apply Finset.card_pos.mpr
  exact ⟨(e, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, rfl⟩⟩

/-- Even edge sets of a subcubic multigraph cannot meet at a vertex unless
they share an edge. Thus edge-disjoint circuit packing and vertex-disjoint
circuit packing agree, even for loops and parallel edges. -/
theorem disjoint_iff_disjoint_incident_of_subcubic_even
    (hc : ∀ v, G.degree v ≤ 3) {A B : Finset E}
    (hA : ∀ v, Even (G.subgraphDegree A v)) (hB : ∀ v, Even (G.subgraphDegree B v)) :
    Disjoint A B ↔ ∀ v, G.subgraphDegree A v = 0 ∨ G.subgraphDegree B v = 0 := by
  classical
  constructor
  · intro hd v
    by_contra hn
    push Not at hn
    have hsum := G.subgraphDegree_le_degree (A ∪ B) v
    rw [G.subgraphDegree_union hd] at hsum
    have h3 := hc v
    obtain ⟨x, hx⟩ := hA v
    obtain ⟨y, hy⟩ := hB v
    omega
  · intro hd
    apply Finset.disjoint_left.mpr
    intro e heA heB
    have ha := G.incident_mem_subgraphDegree_pos heA false
    have hb := G.incident_mem_subgraphDegree_pos heB false
    rcases hd (G.vertex e false) with h | h <;> omega

theorem boundary_singleton_card_le_degree (v : V) :
    (G.boundary {v}).card ≤ G.degree v := by
  classical
  let f (e : E) : Incidence E := (e, decide (G.vertex e false ≠ v))
  apply Finset.card_le_card_of_injOn f
  · intro e he
    change e ∈ G.boundary {v} at he
    change f e ∈ Finset.univ.filter (fun a => G.atVertex a = v)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he
    by_cases h : G.vertex e false = v
    · simp [f, atVertex, h]
    · have h' : G.vertex e true = v := by
        by_contra hh
        exact he (propext ⟨fun h' => (h h').elim, fun h' => (hh h').elim⟩)
      simp [f, atVertex, h, h']
  · intro e _ q _ h
    exact congrArg Prod.fst h

private lemma incident_mem_boundary_singleton {e : E} {b : Bool} {v : V}
    (hv : G.vertex e b = v) (hne : G.vertex e false ≠ G.vertex e true) :
    e ∈ G.boundary {v} := by
  classical
  cases b
  · have h' : G.vertex e true ≠ v := fun h => hne (hv.trans h.symm)
    simp [boundary, hv, h']
  · have h' : G.vertex e false ≠ v := fun h => hne (h.trans hv.symm)
    simp [boundary, hv, h']

/-- In a loopless subcubic graph, the negative edges of a minimum
signature are a matching. The hypotheses on the two edges exclude loops
without requiring looplessness elsewhere. -/
theorem negative_edges_do_not_share_vertex_of_minimum (hm : G.IsMinimumSignature)
    (hc : ∀ v, G.degree v ≤ 3) {e q : E} (he : G.negative e) (hq : G.negative q)
    (hel : G.vertex e false ≠ G.vertex e true) (hql : G.vertex q false ≠ G.vertex q true)
    {b c : Bool} (hv : G.vertex e b = G.vertex q c) : e = q := by
  classical
  let v := G.vertex e b
  let N := G.negEdges
  let B := G.boundary {v}
  have hB : B.card ≤ 3 := (G.boundary_singleton_card_le_degree v).trans (hc v)
  have hbalance : (N ∩ B).card ≤ (B \ N).card := G.minimumSignature_cut_balance hm {v}
  have hsum : (B \ N).card + (N ∩ B).card = B.card := by
    rw [Finset.inter_comm N B]
    exact Finset.card_sdiff_add_card_inter _ _
  by_contra hne
  have hi : ({e, q} : Finset E) ⊆ N ∩ B := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Finset.mem_inter.mpr ⟨(G.mem_negEdges _).mpr he,
        G.incident_mem_boundary_singleton (b := b) rfl hel⟩
    · obtain rfl := Finset.mem_singleton.mp hd
      exact Finset.mem_inter.mpr ⟨(G.mem_negEdges _).mpr hq,
        G.incident_mem_boundary_singleton hv.symm hql⟩
  have htwo := Finset.card_le_card hi
  simp [hne] at htwo
  omega

end Flow8.SignedGraph
