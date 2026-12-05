import Flow8.TwoShore
import Flow8.Reduction
import Flow8.Partition

/-! Turn a cut of size two into the abstract two-shore graph, without losing
sign information or identifying parallel edges. -/

namespace Flow8.SignedGraph

section Reend

variable {V E : Type*} (G : SignedGraph V E)

/-- Renumber the two ends at any selected edge, keeping each incidence sign
with its own vertex. This changes no edge value or flow condition. -/
def swapEnds (q : E → Bool) : SignedGraph V E where
  vertex e b := G.vertex e (if q e then !b else b)
  outward e b := G.outward e (if q e then !b else b)

theorem net_swapEnds [Fintype E] [DecidableEq V] (q : E → Bool) (x : E → ℤ) (v : V) :
    (G.swapEnds q).net x v = G.net x v := by
  unfold net
  apply Finset.sum_congr rfl
  intro e _
  cases h : q e <;> simp [swapEnds, sign, contrib, h, add_comm]

theorem admissible_swapEnds_iff [Fintype E] [DecidableEq V] (q : E → Bool) :
    (G.swapEnds q).FlowAdmissible ↔ G.FlowAdmissible := by
  simp only [FlowAdmissible, IsFlow, G.net_swapEnds]

theorem hasFlow_swapEnds_iff [Fintype E] [DecidableEq V] (q : E → Bool) (k : ℕ) :
    (G.swapEnds q).HasFlow k ↔ G.HasFlow k := by
  simp only [HasFlow, IsFlow, G.net_swapEnds]

end Reend

section Normalize

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E)
variable (S : Finset V)

abbrev LeftShore := {v : V // v ∈ S}
abbrev RightShore := {v : V // v ∉ S}
abbrev LeftInternal := {e : E // G.vertex e false ∈ S ∧ G.vertex e true ∈ S}
abbrev RightInternal := {e : E // G.vertex e false ∉ S ∧ G.vertex e true ∉ S}
abbrev Ports := ↥(G.boundary S)

def leftShoreGraph : SignedGraph (LeftShore S) (G.LeftInternal S) where
  vertex e h := ⟨G.vertex e.val h, by cases h; exacts [e.property.1, e.property.2]⟩
  outward e h := G.outward e.val h

def rightShoreGraph : SignedGraph (RightShore S) (G.RightInternal S) where
  vertex e h := ⟨G.vertex e.val h, by cases h; exacts [e.property.1, e.property.2]⟩
  outward e h := G.outward e.val h

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem underlying_leftShoreGraph :
    (G.leftShoreGraph S).underlying = G.induced S := by
  ext u v
  constructor
  · rintro ⟨hn, e, b, hu, hv⟩
    exact ⟨fun h => hn (Subtype.ext h), e.val, b,
      congrArg Subtype.val hu, congrArg Subtype.val hv⟩
  · rintro ⟨hn, e, b, hu, hv⟩
    have h0 : G.vertex e false ∈ S := by
      cases b <;> first | exact hu.symm ▸ u.property | exact hv.symm ▸ v.property
    have h1 : G.vertex e true ∈ S := by
      cases b <;> first | exact hu.symm ▸ u.property | exact hv.symm ▸ v.property
    exact ⟨fun h => hn (congrArg Subtype.val h), ⟨e, h0, h1⟩, b, Subtype.ext hu, Subtype.ext hv⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem switchesPositive_leftShoreGraph (s : V → ℤ) (hs : G.SwitchesPositive S s) :
    (G.leftShoreGraph S).SwitchesPositive Finset.univ (fun v => s v.val) := by
  refine ⟨fun v _ => hs.1 v.val v.property, ?_⟩
  intro e _ _
  exact hs.2 e.val e.property.1 e.property.2

def leftEnd (e : E) : Bool := if G.vertex e false ∈ S then false else true

omit [Fintype V] in
lemma leftEnd_mem (e : G.Ports S) : G.vertex e.val (G.leftEnd S e.val) ∈ S := by
  have he := (G.mem_boundary_iff (S := S)).mp e.property
  by_cases h : G.vertex e.val false ∈ S
  · simp [leftEnd, h]
  · by_contra hn
    simp [leftEnd, h] at hn
    exact he (propext ⟨fun h' => (h h').elim, fun h' => (hn h').elim⟩)

omit [Fintype V] in
lemma rightEnd_notMem (e : G.Ports S) : G.vertex e.val (!(G.leftEnd S e.val)) ∉ S := by
  have he := (G.mem_boundary_iff (S := S)).mp e.property
  by_cases h : G.vertex e.val false ∈ S
  · intro hn
    simp only [leftEnd, if_pos h, Bool.not_false] at hn
    exact he (propext ⟨fun _ => hn, fun _ => h⟩)
  · simp [leftEnd, h]

noncomputable def portEquiv (h : (G.boundary S).card = 2) : Bool ≃ G.Ports S :=
  Fintype.equivOfCardEq (by simp [h])

/-- The two-shore presentation of an arbitrary cut of cardinality two. -/
noncomputable def presentTwoShore (h : (G.boundary S).card = 2) :
    TwoShore (LeftShore S) (RightShore S) (G.LeftInternal S) (G.RightInternal S) where
  left := G.leftShoreGraph S
  right := G.rightShoreGraph S
  lport b := ⟨G.vertex (G.portEquiv S h b).val (G.leftEnd S (G.portEquiv S h b).val),
    G.leftEnd_mem S (G.portEquiv S h b)⟩
  rport b := ⟨G.vertex (G.portEquiv S h b).val (!(G.leftEnd S (G.portEquiv S h b).val)),
    G.rightEnd_notMem S (G.portEquiv S h b)⟩
  lout b := G.outward (G.portEquiv S h b).val (G.leftEnd S (G.portEquiv S h b).val)
  rout b := G.outward (G.portEquiv S h b).val (!(G.leftEnd S (G.portEquiv S h b).val))

def shoreVertices : LeftShore S ⊕ RightShore S ≃ V := Equiv.sumCompl (· ∈ S)

private noncomputable def shoreEdgeInclude (h : (G.boundary S).card = 2) :
    G.LeftInternal S ⊕ (G.RightInternal S ⊕ Bool) → E :=
  Sum.elim Subtype.val (Sum.elim Subtype.val (fun b => (G.portEquiv S h b).val))

omit [Fintype V] in
private theorem shoreEdgeInclude_bij (h : (G.boundary S).card = 2) :
    Function.Bijective (G.shoreEdgeInclude S h) := by
  have hnotLeft (c : G.Ports S) :
      ¬ (G.vertex c.val false ∈ S ∧ G.vertex c.val true ∈ S) := by
    rintro ⟨a, b⟩
    exact ((G.mem_boundary_iff (S := S)).mp c.property)
      (propext ⟨fun _ => b, fun _ => a⟩)
  have hnotRight (c : G.Ports S) :
      ¬ (G.vertex c.val false ∉ S ∧ G.vertex c.val true ∉ S) := by
    rintro ⟨a, b⟩
    exact ((G.mem_boundary_iff (S := S)).mp c.property)
      (propext ⟨fun hh => (a hh).elim, fun hh => (b hh).elim⟩)
  constructor
  · intro a b hab
    rcases a with a | (a | a) <;> rcases b with b | (b | b)
    · exact congrArg Sum.inl (Subtype.ext hab)
    · change a.val = b.val at hab
      exact (b.property.1 (hab ▸ a.property.1)).elim
    · change a.val = (G.portEquiv S h b).val at hab
      exact ((hnotLeft (G.portEquiv S h b)) (hab ▸ a.property)).elim
    · change a.val = b.val at hab
      exact (a.property.1 (hab.symm ▸ b.property.1)).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hab)
    · change a.val = (G.portEquiv S h b).val at hab
      exact ((hnotRight (G.portEquiv S h b)) (hab ▸ a.property)).elim
    · change (G.portEquiv S h a).val = b.val at hab
      exact ((hnotLeft (G.portEquiv S h a)) (hab.symm ▸ b.property)).elim
    · change (G.portEquiv S h a).val = b.val at hab
      exact ((hnotRight (G.portEquiv S h a)) (hab.symm ▸ b.property)).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) ((G.portEquiv S h).injective (Subtype.ext hab))
  · intro e
    by_cases h0 : G.vertex e false ∈ S <;> by_cases h1 : G.vertex e true ∈ S
    · exact ⟨.inl ⟨e, h0, h1⟩, rfl⟩
    · have hb : e ∈ G.boundary S := (G.mem_boundary_iff).mpr (fun he => h1 (he ▸ h0))
      let c : G.Ports S := ⟨e, hb⟩
      exact ⟨.inr (.inr ((G.portEquiv S h).symm c)),
        congrArg Subtype.val ((G.portEquiv S h).apply_symm_apply c)⟩
    · have hb : e ∈ G.boundary S := (G.mem_boundary_iff).mpr (fun he => h0 (he.symm ▸ h1))
      let c : G.Ports S := ⟨e, hb⟩
      exact ⟨.inr (.inr ((G.portEquiv S h).symm c)),
        congrArg Subtype.val ((G.portEquiv S h).apply_symm_apply c)⟩
    · exact ⟨.inr (.inl ⟨e, h0, h1⟩), rfl⟩

noncomputable def shoreEdges (h : (G.boundary S).card = 2) :
    G.LeftInternal S ⊕ (G.RightInternal S ⊕ Bool) ≃ E :=
  Equiv.ofBijective (G.shoreEdgeInclude S h) (G.shoreEdgeInclude_bij S h)

noncomputable def swapAtPorts (e : E) : Bool := by
  classical
  exact if e ∈ G.boundary S then G.leftEnd S e else false

omit [Fintype V] in
private lemma swapAtPorts_left (e : G.LeftInternal S) : G.swapAtPorts S e.val = false := by
  simp [swapAtPorts, G.mem_boundary_iff, e.property.1, e.property.2]

omit [Fintype V] in
private lemma swapAtPorts_right (e : G.RightInternal S) : G.swapAtPorts S e.val = false := by
  simp [swapAtPorts, G.mem_boundary_iff, e.property.1, e.property.2]

omit [Fintype V] in
private lemma swapAtPorts_port (e : G.Ports S) : G.swapAtPorts S e.val = G.leftEnd S e.val := by
  simp [swapAtPorts, e.property]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem graph_eq_of_fields {G H : SignedGraph V E} (he : G.vertex = H.vertex)
    (hs : G.outward = H.outward) : G = H := by
  cases G
  cases H
  simp_all

private theorem endpoint_bool (b c : Bool) :
    (if c then !b else b) = (if b then !c else c) := by cases b <;> cases c <;> rfl

omit [Fintype V] in
/-- The presentation recovers the original after relabeling vertices and
edges, with edge-end renumbering only at the cut. -/
theorem reindex_presentTwoShore (h : (G.boundary S).card = 2) :
    ((G.presentTwoShore S h).graph.reindex (shoreVertices S) (G.shoreEdges S h)) =
      G.swapEnds (G.swapAtPorts S) := by
  apply graph_eq_of_fields
  · funext e b
    obtain ⟨a, rfl⟩ := (G.shoreEdges S h).surjective e
    simp only [reindex, Equiv.symm_apply_apply, swapEnds]
    rcases a with a | (a | a)
    · change G.vertex a.val b = G.vertex a.val (if G.swapAtPorts S a.val then !b else b)
      simp [G.swapAtPorts_left S a]
    · change G.vertex a.val b = G.vertex a.val (if G.swapAtPorts S a.val then !b else b)
      simp [G.swapAtPorts_right S a]
    · let c : G.Ports S := G.portEquiv S h a
      change _ = G.vertex c.val (if G.swapAtPorts S c.val then !b else b)
      rw [G.swapAtPorts_port, endpoint_bool]
      cases b <;> rfl
  · funext e b
    obtain ⟨a, rfl⟩ := (G.shoreEdges S h).surjective e
    simp only [reindex, Equiv.symm_apply_apply, swapEnds]
    rcases a with a | (a | a)
    · change G.outward a.val b = G.outward a.val (if G.swapAtPorts S a.val then !b else b)
      simp [G.swapAtPorts_left S a]
    · change G.outward a.val b = G.outward a.val (if G.swapAtPorts S a.val then !b else b)
      simp [G.swapAtPorts_right S a]
    · let c : G.Ports S := G.portEquiv S h a
      change _ = G.outward c.val (if G.swapAtPorts S c.val then !b else b)
      rw [G.swapAtPorts_port, endpoint_bool]
      cases b <;> rfl

omit [Fintype V] in
theorem hasFlow_presentTwoShore_iff (h : (G.boundary S).card = 2) (k : ℕ) :
    (G.presentTwoShore S h).graph.HasFlow k ↔ G.HasFlow k := by
  rw [← ((G.presentTwoShore S h).graph.hasFlow_reindex_iff (shoreVertices S) (G.shoreEdges S h) k),
    G.reindex_presentTwoShore, G.hasFlow_swapEnds_iff]

omit [Fintype V] in
theorem admissible_presentTwoShore_iff (h : (G.boundary S).card = 2) :
    (G.presentTwoShore S h).graph.FlowAdmissible ↔ G.FlowAdmissible := by
  rw [← ((G.presentTwoShore S h).graph.flowAdmissible_reindex_iff (shoreVertices S)
    (G.shoreEdges S h)), G.reindex_presentTwoShore, G.admissible_swapEnds_iff]

omit [Fintype V] in
theorem degree_swapEnds (q : E → Bool) (v : V) : (G.swapEnds q).degree v = G.degree v := by
  classical
  let B : Incidence E ≃ Incidence E :=
    { toFun := fun a => (a.1, if q a.1 then !a.2 else a.2)
      invFun := fun a => (a.1, if q a.1 then !a.2 else a.2)
      left_inv := fun a => by cases h : q a.1 <;> simp [h]
      right_inv := fun a => by cases h : q a.1 <;> simp [h] }
  have h (a : Incidence E) : (G.swapEnds q).atVertex a = G.atVertex (B a) := rfl
  have heq : (Finset.univ.filter fun a : Incidence E => (G.swapEnds q).atVertex a = v).map B.toEmbedding =
      Finset.univ.filter fun a : Incidence E => G.atVertex a = v := by
    ext b
    obtain ⟨a, rfl⟩ := B.surjective b
    simp [h]
  unfold degree
  rw [← heq, Finset.card_map]

omit [Fintype V] in
theorem cubic_presentTwoShore_iff (h : (G.boundary S).card = 2) :
    (G.presentTwoShore S h).graph.Cubic ↔ G.Cubic := by
  rw [← ((G.presentTwoShore S h).graph.cubic_reindex_iff (shoreVertices S)
    (G.shoreEdges S h)), G.reindex_presentTwoShore]
  simp only [Cubic, G.degree_swapEnds]

theorem rightShore_card_lt (h : S.Nonempty) :
    Fintype.card (RightShore S) < Fintype.card V := by
  obtain ⟨v, hv⟩ := h
  exact Fintype.card_subtype_lt (fun hn => hn hv)

end Normalize
end Flow8.SignedGraph
