import Flow8.DevosSeed.WateringGlue

/-! The elementary watering bases in the structural proof. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

/-- A lone negative loop admits either prescribed parity. The ternary
coordinate can be kept equal to one in both solutions. -/
theorem watering_negative_loop (e : E) (hl : G.vertex e false = G.vertex e true)
    (hn : G.negative e) (p : ZMod 2) :
    ∃ w : G.WateringOn ({e} : Finset E), G.negativeParityOn w.binarySupport = p := by
  let two (f : E) : ZMod 2 := if f = e then p else 0
  let three (f : E) : ZMod 3 := if f = e then 1 else 0
  have ht : ∀ v, G.netTwo two v = 0 := by
    intro v
    unfold netTwo
    rw [Finset.sum_eq_single e]
    · by_cases hv : G.vertex e false = v
      · have h : p + p = 0 := by
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [← two_mul, h2, zero_mul]
        simpa [two, ← hl, hv] using h
      · simp [two, ← hl, hv]
    · intro f _ hf
      simp [two,hf]
    · simp
  have hsign : G.sign e false = G.sign e true := by
    unfold sign
    rw [hn]
  have hh : (G.sign e false : ZMod 3) + (G.sign e true : ZMod 3) ≠ 0 := by
    rw [← hsign]
    rcases G.sign_eq e false with h|h <;> rw [h] <;> decide
  have hnet (v : V) : G.netThree three v =
      if G.vertex e false = v then (G.sign e false : ZMod 3) + (G.sign e true : ZMod 3) else 0 := by
    unfold netThree
    rw [Finset.sum_eq_single e]
    · by_cases hv : G.vertex e false = v <;> simp [three,← hl,hv]
    · intro f _ hf
      simp [three,hf]
    · simp
  let w : G.WateringOn ({e} : Finset E) := {
    two := two
    three := three
    zero_out := by
      intro f hf
      have hne : f ≠ e := fun h => hf (Finset.mem_singleton.mpr h)
      simp [two,three,hne]
    nonzero_in := by
      intro f hf
      have h := Finset.mem_singleton.mp hf
      exact Or.inr (by simp [three,h])
    binary_conserved := ht
    ternary_conserved := by
      intro v
      rw [hnet]
      by_cases hv : G.vertex e false = v
      · simpa [supportDegree,incidenceDegree,wateringTernary,← hl,hv] using hh
      · simp [supportDegree,incidenceDegree,wateringTernary,← hl,hv] }
  refine ⟨w, ?_⟩
  have hs : w.binarySupport = if p = 0 then ∅ else {e} := by
    ext f
    rw [w.mem_binarySupport]
    change two f ≠ 0 ↔ f ∈ _
    by_cases h : p = 0 <;> simp [two,h]
  rw [hs]
  by_cases hp : p = 0
  · simp [hp]
  · have h1 : p = 1 := by
      have hv : p.val ≤ 1 := by have := ZMod.val_lt p; omega
      have hv' : p.val ≠ 0 := fun hz => hp ((ZMod.val_eq_zero p).mp hz)
      have hVal : p.val = 1 := by omega
      simpa [hVal] using (ZMod.natCast_zmod_val p).symm
    classical
    rw [if_neg hp, negativeParityOn]
    have hF : ({e} : Finset E).filter G.negative = {e} := Finset.filter_eq_self.mpr (by
      intro f hf
      obtain rfl := Finset.mem_singleton.mp hf
      exact hn)
    rw [hF, Finset.card_singleton, h1]
    rfl

/-- A circuit with at least two vertices, or an unbalanced circuit of
arbitrary size, has a watering supported on its own edges. -/
theorem watering_on_circuit [Fintype V] {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (hgood : ¬ G.BalancedOn C ∨ 2 ≤ X.card) :
    ∃ f : G.WateringOn C, f.binarySupport = C := by
  classical
  have J := G.circuitShore_of_circuitOn hC (Finset.Subset.refl C)
  have hrem : G.RemovableCircuitOn C C X := by
    refine ⟨Finset.Subset.refl _, hC, ?_⟩
    by_cases hb : G.BalancedOn C
    · obtain ⟨s,hs,hcomp⟩ := hb
      right
      refine ⟨s,hs,hcomp,?_⟩
      have hX : 2 ≤ X.card := hgood.resolve_left (fun h => h ⟨s,hs,hcomp⟩)
      have hfilter : X.filter (fun v => G.subgraphDegree C v = 2) = X :=
        Finset.filter_eq_self.mpr hC.degree
      rw [hfilter]
      omega
    · exact Or.inl hb
  have hz : G.outsideSupport C X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact J.not_mem_outside (G.outsideSupport_subset C X he) he
  have hm : ∀ v, G.subgraphDegree C v ≤ 3 := by
    intro v
    rw [← G.supportDegree_eq_subgraphDegree]
    by_cases hv : v ∈ X
    · rw [J.internal_degree v hv]
      decide
    · simp [J.degree_not_mem hv]
  have w : G.WateringOn (G.outsideSupport C X) := hz.symm ▸ G.emptyWatering
  have hw : w.binarySupport = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have h := w.binarySupport_subset he
    rw [hz] at h
    exact Finset.notMem_empty _ h
  obtain ⟨f,_,hf⟩ := G.watering_extend_removable hrem w hm
  exact ⟨f, by simpa [hw] using hf⟩

/-- Every nonempty restricted edge selection allows one leaf edge to be
peeled off. This is the precise induction hypothesis needed for forests. -/
def LeafPeelable (A : Finset E) : Prop :=
  ∀ B ⊆ A, B.Nonempty → ∃ e ∈ B, G.vertex e false ≠ G.vertex e true ∧
    ∃ b : Bool, G.supportDegree (B.erase e) (G.vertex e b) = 0

/-- A forest of maximum degree three can be watered with zero binary
support by gluing one leaf at a time. -/
theorem watering_zero_binary_of_leafPeelable (A : Finset E)
    (hLeaf : G.LeafPeelable A) (hmax : ∀ v, G.supportDegree A v ≤ 3) :
    ∃ f : G.WateringOn A, f.binarySupport = ∅ := by
  classical
  have aux : ∀ B ⊆ A, ∃ f : G.WateringOn B, f.binarySupport = ∅ := by
    intro B
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      intro hB
      by_cases h : B.Nonempty
      · obtain ⟨e,he,hends,b,hb⟩ := hLeaf B hB h
        let W := B.erase e
        have hW : W ⊂ B := Finset.erase_ssubset he
        obtain ⟨w,hw⟩ := ih W hW ((Finset.erase_subset e B).trans hB)
        have hD (k : Bool) : G.supportDegree W (G.vertex e k) ≤ 2 := by
          have hl := (G.supportDegree_mono hB (G.vertex e k)).trans (hmax _)
          have hde : G.supportDegree B (G.vertex e k) =
              G.incidenceDegree e (G.vertex e k) + G.supportDegree W (G.vertex e k) := by
            have hBW : insert e W = B := Finset.insert_erase he
            have heW : e ∉ W := Finset.notMem_erase e B
            unfold supportDegree
            conv_lhs => rw [← hBW]
            rw [Finset.sum_insert heW]
          have hp := G.incidenceDegree_pos_of_end e k
          omega
        have hWN : e ∉ W := Finset.notMem_erase _ _
        cases b
        · have hsep : G.VertexSeparated (∅ : Finset E) W := fun v => Or.inl (by simp [supportDegree])
          have hu : e ∉ (∅ : Finset E) ∪ W := by simpa using hWN
          obtain ⟨f,hf⟩ := G.watering_glue_bridge G.emptyWatering w hsep e hu hends
            (by simp [supportDegree]) hb (by simp [supportDegree]) (hD true)
          have H : ∃ f : G.WateringOn (insert e ((∅ : Finset E) ∪ W)),
              f.binarySupport = G.emptyWatering.binarySupport ∪ w.binarySupport := ⟨f,hf⟩
          have heq : insert e ((∅ : Finset E) ∪ W) = B := by
            simp [W, Finset.insert_erase he]
          rw [heq] at H
          simpa [hw] using H
        · have hsep : G.VertexSeparated W (∅ : Finset E) := fun v => Or.inr (by simp [supportDegree])
          have hu : e ∉ W ∪ (∅ : Finset E) := by simpa using hWN
          obtain ⟨f,hf⟩ := G.watering_glue_bridge w G.emptyWatering hsep e hu hends
            (hD false) (by simp [supportDegree]) hb (by simp [supportDegree])
          have H : ∃ f : G.WateringOn (insert e (W ∪ (∅ : Finset E))),
              f.binarySupport = w.binarySupport ∪ G.emptyWatering.binarySupport := ⟨f,hf⟩
          have heq : insert e (W ∪ (∅ : Finset E)) = B := by
            simp [W, Finset.insert_erase he]
          rw [heq] at H
          simpa [hw] using H
      · have h0 := Finset.not_nonempty_iff_eq_empty.mp h
        subst B
        exact ⟨G.emptyWatering,G.binarySupport_emptyWatering⟩
  exact aux A (Finset.Subset.refl _)

end Flow8.SignedGraph
