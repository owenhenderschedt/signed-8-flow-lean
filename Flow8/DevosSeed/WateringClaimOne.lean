import Flow8.DevosSeed.WateringWitnessCuts
import Flow8.DevosSeed.WateringGlueForest

/-! Claim 1: a minimal bad watering target has connected selected support
and there is no bridge. Ambient isolated vertices are omitted. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

theorem exists_incident_of_supportDegree_pos {A : Finset E} {v : V}
    (h : 0 < G.supportDegree A v) : ∃ e ∈ A, ∃ b : Bool, G.vertex e b = v := by
  classical
  by_contra hn
  have hz : G.supportDegree A v = 0 := by
    unfold supportDegree
    refine Finset.sum_eq_zero fun e he => ?_
    have h0 : G.vertex e false ≠ v := fun hv => hn ⟨e,he,false,hv⟩
    have h1 : G.vertex e true ≠ v := fun hv => hn ⟨e,he,true,hv⟩
    simp [incidenceDegree,h0,h1]
  omega

private theorem union_inside_outside_of_no_border {A : Finset E} {X : Finset V}
    (hcut : G.borderSupport A X = ∅) :
    G.insideSupport A X ∪ G.outsideSupport A X = A := by
  classical
  ext e
  by_cases hA : e ∈ A
  · have he : e ∉ G.borderSupport A X := by simp [hcut]
    have hB : G.vertex e false ∈ X ↔ G.vertex e true ∈ X :=
      G.ends_mem_iff_of_not_border hA he false
    by_cases hx : G.vertex e false ∈ X
    · have hy := hB.mp hx
      simp [insideSupport,outsideSupport,hA,hx,hy]
    · have hy : G.vertex e true ∉ X := fun hy => hx (hB.mpr hy)
      simp [insideSupport,outsideSupport,hA,hx,hy]
  · simp [insideSupport,outsideSupport,hA]

private theorem edge_reachable_ch1 (T : Set E) (e : E) (he : e ∈ T) (b : Bool) :
    (G.underlyingOn T).Reachable (G.vertex e b) (G.vertex e (!b)) := by
  by_cases h : G.vertex e b = G.vertex e (!b)
  · rw [h]
  · exact (show (G.underlyingOn T).Adj _ _ from ⟨h,e,he,b,rfl,rfl⟩).reachable

namespace MinimalBadWatering

variable {G} {A : Finset E} {t : Option (ZMod 2)}
variable (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
include bad

private theorem contradiction_of_join {B D : Finset E}
    (hB : B ⊂ A) (hD : D ⊂ A) (hd : Disjoint B D)
    (hW : G.WateringWitnessOn A → G.WateringWitnessOn B ∨ G.WateringWitnessOn D)
    (join : ∀ (w : G.WateringOn B) (z : G.WateringOn D),
      ∃ f : G.WateringOn A, f.binarySupport = w.binarySupport ∪ z.binarySupport) : False := by
  classical
  have hw₀ : Nonempty (G.WateringOn B) :=
    (G.wateringTargetOn_none_iff B).mp (bad.smaller B hB none trivial)
  have hz₀ : Nonempty (G.WateringOn D) :=
    (G.wateringTargetOn_none_iff D).mp (bad.smaller D hD none trivial)
  have hpar (w : G.WateringOn B) (z : G.WateringOn D) (f : G.WateringOn A)
      (hf : f.binarySupport = w.binarySupport ∪ z.binarySupport) :
      G.negativeParityOn f.binarySupport =
        G.negativeParityOn w.binarySupport + G.negativeParityOn z.binarySupport := by
    rw [hf]
    exact G.negativeParityOn_union (Finset.disjoint_left.mpr (fun e hw hz =>
      Finset.disjoint_left.mp hd (w.binarySupport_subset hw) (z.binarySupport_subset hz)))
  cases t with
  | none =>
    obtain ⟨w⟩ := hw₀
    obtain ⟨z⟩ := hz₀
    obtain ⟨f,_⟩ := join w z
    exact bad.bad ((G.wateringTargetOn_none_iff A).mpr ⟨f⟩)
  | some p =>
    rcases hW ((wateringTargetAllowed_some G.WateringWitnessOn A p).mp bad.allowed) with hL|hR
    · obtain ⟨z⟩ := hz₀
      let q := p - G.negativeParityOn z.binarySupport
      have hw := bad.smaller B hB (some q) ((wateringTargetAllowed_some G.WateringWitnessOn B q).mpr hL)
      obtain ⟨w,hw⟩ := (G.wateringTargetOn_some_iff B q).mp hw
      obtain ⟨f,hf⟩ := join w z
      have hp := hpar w z f hf
      rw [hw] at hp
      exact bad.bad ((G.wateringTargetOn_some_iff A p).mpr ⟨f, hp.trans (sub_add_cancel ..)⟩)
    · obtain ⟨w⟩ := hw₀
      let q := p - G.negativeParityOn w.binarySupport
      have hz := bad.smaller D hD (some q) ((wateringTargetAllowed_some G.WateringWitnessOn D q).mpr hR)
      obtain ⟨z,hz⟩ := (G.wateringTargetOn_some_iff D q).mp hz
      obtain ⟨f,hf⟩ := join w z
      have hp := hpar w z f hf
      rw [hz, add_comm] at hp
      exact bad.bad ((G.wateringTargetOn_some_iff A p).mpr ⟨f, hp.trans (sub_add_cancel ..)⟩)

/-- Claim 1, the singleton-cut exclusion, allowing one or both sides to
become isolated vertices after the cut is deleted. -/
theorem no_single_cut (X : Finset V) : (G.borderSupport A X).card ≠ 1 := by
  intro hcut
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hcut
  have he' : e ∈ G.borderSupport A X := by simp [he]
  have heA : e ∈ A := G.borderSupport_subset A X he'
  let B := G.insideSupport A X
  let D := G.outsideSupport A X
  have hB : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨G.insideSupport_subset A X,fun h =>
    G.inside_not_mem_border (show e ∈ B from h.symm ▸ heA) he'⟩
  have hD : D ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨G.outsideSupport_subset A X,fun h =>
    G.outside_disjoint_border (show e ∈ D from h.symm ▸ heA) he'⟩
  have hs : G.VertexSeparated B D := G.vertexSeparated_inside_outside A X
  have hmax : ∀ v, G.supportDegree A v ≤ 3 :=
    fun v => by simpa [G.supportDegree_eq_subgraphDegree] using bad.shrubbery.subcubic v
  exact bad.contradiction_of_join hB hD (VertexSeparated.disjoint G hs)
    (G.wateringWitnessOn_one_side_of_small_border (Nat.le_of_eq hcut))
    (fun w z => G.watering_glue_single_cut he hmax w z)

/-- Claim 1, the disconnected-support exclusion. -/
theorem no_empty_cut_split {X : Finset V}
    (hc : G.borderSupport A X = ∅)
    (hBne : (G.insideSupport A X).Nonempty) (hDne : (G.outsideSupport A X).Nonempty) : False := by
  let B := G.insideSupport A X
  let D := G.outsideSupport A X
  have hsep : G.VertexSeparated B D := G.vertexSeparated_inside_outside A X
  have hd := VertexSeparated.disjoint G hsep
  have heq : B ∪ D = A := G.union_inside_outside_of_no_border hc
  obtain ⟨e,he⟩ := hBne
  obtain ⟨f,hf⟩ := hDne
  have hB : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨G.insideSupport_subset A X,fun h =>
    Finset.disjoint_left.mp hd (h.symm ▸ G.outsideSupport_subset A X hf) hf⟩
  have hD : D ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨G.outsideSupport_subset A X,fun h =>
    Finset.disjoint_left.mp hd he (h.symm ▸ G.insideSupport_subset A X he)⟩
  refine bad.contradiction_of_join hB hD hd
    (G.wateringWitnessOn_one_side_of_small_border (by simp [hc])) ?_
  intro w z
  have h : ∃ f : G.WateringOn (B ∪ D), f.binarySupport = w.binarySupport ∪ z.binarySupport :=
    ⟨WateringOn.glue G w z hsep, WateringOn.glue_binarySupport G w z hsep⟩
  rwa [heq] at h

omit bad in
theorem bridgelessOn (h : G.MinimalBadWatering G.WateringWitnessOn A t) [Fintype V] :
    G.BridgelessOn A := by
  classical
  intro e he
  by_contra hn
  let K := G.underlyingOn (↑(A.erase e) : Set E)
  let X : Finset V := Finset.univ.filter (fun v => K.Reachable (G.vertex e false) v)
  have hX (v : V) : v ∈ X ↔ K.Reachable (G.vertex e false) v := by simp [X]
  have h0 : G.vertex e false ∈ X := (hX _).mpr (.refl _)
  have h1 : G.vertex e true ∉ X := fun h => hn ((hX _).mp h)
  have hcut : G.borderSupport A X = {e} := by
    ext f
    constructor
    · intro hf
      apply Finset.mem_singleton.mpr
      by_contra hne
      have hA := G.borderSupport_subset A X hf
      have hF : f ∈ A.erase e := Finset.mem_erase.mpr ⟨hne,hA⟩
      have r₀ := G.edge_reachable_ch1 (↑(A.erase e) : Set E) f hF false
      have r₁ := G.edge_reachable_ch1 (↑(A.erase e) : Set E) f hF true
      apply (Finset.mem_filter.mp hf).2
      apply propext
      rw [hX, hX]
      exact ⟨fun h => h.trans r₀, fun h => h.trans r₁⟩
    · intro hf
      obtain rfl := Finset.mem_singleton.mp hf
      exact Finset.mem_filter.mpr ⟨he, fun h => h1 (h ▸ h0)⟩
  exact h.no_single_cut X (by simp [hcut])

end MinimalBadWatering

noncomputable def wateringVertices [Fintype V] (A : Finset E) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => 0 < G.supportDegree A v)

theorem mem_wateringVertices [Fintype V] {A : Finset E} {v : V} :
    v ∈ G.wateringVertices A ↔ 0 < G.supportDegree A v := by
  classical
  simp [wateringVertices]

namespace MinimalBadWatering

variable {G} {A : Finset E} {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
include bad
variable [Fintype V]

theorem active_reachable {u v : V} (u' : u ∈ G.wateringVertices A) (v' : v ∈ G.wateringVertices A) :
    (G.underlyingOn (↑A : Set E)).Reachable u v := by
  classical
  by_contra hn
  let K := G.underlyingOn (↑A : Set E)
  let X := Finset.univ.filter (fun v => K.Reachable u v)
  have hX (v : V) : v ∈ X ↔ K.Reachable u v := by simp [X]
  have hQ (e : E) (he : e ∈ A) (b : Bool) :
      G.vertex e b ∈ X ↔ G.vertex e (!b) ∈ X := by
    rw [hX,hX]
    exact ⟨fun h => h.trans (G.edge_reachable_ch1 (↑A : Set E) e he b),
      fun h => h.trans (G.edge_reachable_ch1 (↑A : Set E) e he b).symm⟩
  have hz : G.borderSupport A X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact (Finset.mem_filter.mp he).2 (propext (hQ e (G.borderSupport_subset A X he) false))
  obtain ⟨e,he,b,hb⟩ := G.exists_incident_of_supportDegree_pos (G.mem_wateringVertices.mp u')
  obtain ⟨f,hf,c,hc⟩ := G.exists_incident_of_supportDegree_pos (G.mem_wateringVertices.mp v')
  have hu : G.vertex e b ∈ X := (hX _).mpr (hb.symm ▸ .refl u)
  have hv : G.vertex f c ∉ X := fun hv => hn (hc ▸ (hX _).mp hv)
  have hB : (G.insideSupport A X).Nonempty := by
    refine ⟨e, Finset.mem_filter.mpr ⟨he,?_⟩⟩
    cases b
    · exact ⟨hu,(hQ e he false).mp hu⟩
    · exact ⟨(hQ e he true).mp hu,hu⟩
  have hD : (G.outsideSupport A X).Nonempty := by
    refine ⟨f, Finset.mem_filter.mpr ⟨hf,?_⟩⟩
    cases c
    · exact ⟨hv,fun h => hv ((hQ f hf false).mpr h)⟩
    · exact ⟨fun h => hv ((hQ f hf true).mpr h),hv⟩
  exact bad.no_empty_cut_split hz hB hD

theorem connected_active : G.ConnectedOn A (G.wateringVertices A) := by
  classical
  let X := G.wateringVertices A
  have hne : Nonempty (↑X : Set V) := by
    obtain ⟨e,he⟩ := bad.nonempty_of_theta_selector
    exact ⟨⟨G.vertex e false, G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end he false)⟩⟩
  letI : Nonempty (↑X : Set V) := hne
  refine ⟨?_⟩
  rintro ⟨u,hu⟩ ⟨v,hv⟩
  obtain ⟨p⟩ := bad.active_reachable hu hv
  have hLift : ∀ {u v : V} (q : (G.underlyingOn (↑A : Set E)).Walk u v)
      (hU : u ∈ X) (hV : v ∈ X),
      ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)).Reachable ⟨u,hU⟩ ⟨v,hV⟩ := by
    intro u v q
    induction q with
    | nil => intro hu hv; exact .refl _
    | @cons u v w ha q ih =>
      intro hu hw
      have hv : v ∈ X := by
        obtain ⟨_,e,he,b,_,he'⟩ := ha
        exact G.mem_wateringVertices.mpr (he' ▸ G.supportDegree_pos_of_end he (!b))
      exact (show ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)).Adj ⟨u,hu⟩ ⟨v,hv⟩ from
        ha).reachable.trans (ih hv hw)
  exact hLift p hu hv

end MinimalBadWatering

end Flow8.SignedGraph
