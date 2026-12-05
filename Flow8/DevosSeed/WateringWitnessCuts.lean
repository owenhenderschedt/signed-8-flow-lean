import Flow8.DevosSeed.WateringMinimalTheta
import Flow8.DevosSeed.WateringGlueShore

/-! A negative-loop or unbalanced-theta witness stays in one shore of an
empty or singleton cut. This gives the parity side of Claim 1. -/

namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

theorem borderSupport_eq_boundaryOn (A : Finset E) (X : Finset V) :
    G.borderSupport A X = G.boundaryOn A X := by
  ext e
  simp [borderSupport]

theorem ends_mem_iff_of_not_border {A : Finset E} {X : Finset V} {e : E}
    (he : e ∈ A) (hn : e ∉ G.borderSupport A X) (b : Bool) :
    G.vertex e b ∈ X ↔ G.vertex e (!b) ∈ X := by
  have h : (G.vertex e false ∈ X) = (G.vertex e true ∈ X) :=
    Classical.not_not.mp (fun hb => hn (Finset.mem_filter.mpr ⟨he,hb⟩))
  cases b
  · exact Iff.of_eq h
  · exact Iff.of_eq h.symm

/-- A walk using only noncut edges has the same shore membership
at all vertices along it. -/
theorem actual_walk_stays_on_shore {A : Finset E} {X : Finset V} {u v : V}
    (p : G.ActualWalk u v) (hp : ∀ e ∈ p.edges, e ∈ A ∧ e ∉ G.borderSupport A X) :
    ∀ x ∈ p.vertices, x ∈ X ↔ u ∈ X := by
  induction p with
  | nil u =>
    intro x hx
    obtain rfl : x = u := by simpa [Walk.vertices] using hx
    rfl
  | cons e b p ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Iff.rfl
    · have ht := ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)) x hx
      have ⟨ha,hs⟩ := hp e List.mem_cons_self
      exact ht.trans (G.ends_mem_iff_of_not_border ha hs b).symm

theorem actual_trail_not_cross_of_same_shore {A : Finset E} {X : Finset V} {u v : V}
    (hSmall : (G.borderSupport A X).card ≤ 1) (p : G.ActualWalk u v)
    (hnod : p.edges.Nodup) (hA : ∀ e ∈ p.edges, e ∈ A) (he : u ∈ X ↔ v ∈ X) :
    ∀ f ∈ p.edges, f ∉ G.borderSupport A X := by
  induction p with
  | nil => intro f hf; simp [Walk.edges] at hf
  | @cons e b z p ih =>
    have hap : e ∈ A := hA e List.mem_cons_self
    have htail : ∀ f ∈ p.edges, f ∈ A := fun f hf => hA f (List.mem_cons_of_mem _ hf)
    have hnodE := List.nodup_cons.mp hnod
    have hen : e ∉ G.borderSupport A X := by
      intro hC
      have htl : ∀ f ∈ p.edges, f ∈ A ∧ f ∉ G.borderSupport A X := by
        intro f hf
        refine ⟨htail f hf, fun hy => ?_⟩
        have hh := Finset.card_le_one.mp hSmall e hC f hy
        exact hnodE.1 (hh.symm ▸ hf)
      have hz := G.actual_walk_stays_on_shore p htl z p.end_mem_vertices
      have hB : G.vertex e b ∈ X ↔ G.vertex e (!b) ∈ X := he.trans hz
      apply (Finset.mem_filter.mp hC).2
      cases b
      · exact propext hB
      · exact propext hB.symm
    have hB := G.ends_mem_iff_of_not_border hap hen b
    intro f hf
    rcases List.mem_cons.mp hf with rfl | h
    · exact hen
    · exact ih hnodE.2 htail (hB.symm.trans he) f h

/-- A concrete circuit crosses any shore an even number of times.
In particular it cannot use the unique edge of a one-edge cut. -/
theorem circuit_border_empty_of_small_border {A C : Finset E} {X Y : Finset V}
    (hC : G.CircuitOn C Y) (hCA : C ⊆ A) (hsmall : (G.borderSupport A X).card ≤ 1) :
    G.borderSupport C X = ∅ := by
  classical
  have J := G.circuitShore_of_circuitOn hC (Finset.Subset.refl C)
  have h := congrArg (fun n : ℕ => (n : ZMod 2)) (G.sum_subgraphDegree_eq_inside_boundary C X)
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h2,zero_mul,zero_add] at h
  have h0 : (∑ v ∈ X, (G.subgraphDegree C v : ZMod 2)) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [← G.supportDegree_eq_subgraphDegree]
    by_cases hv : v ∈ Y
    · simp [J.internal_degree v hv,h2]
    · simp [J.degree_not_mem hv]
  rw [h0, ← G.borderSupport_eq_boundaryOn] at h
  have hp : Even (G.borderSupport C X).card := ZMod.natCast_eq_zero_iff_even.mp h.symm
  have hs : G.borderSupport C X ⊆ G.borderSupport A X := Finset.filter_subset_filter _ hCA
  have hN := (Finset.card_le_card hs).trans hsmall
  obtain ⟨k,hk⟩ := hp
  exact Finset.card_eq_zero.mp (by omega)

/-- The parity-control witness lies entirely in one of the shores of
a cut with at most one edge. -/
theorem wateringWitnessOn_one_side_of_small_border {A : Finset E} {X : Finset V}
    (hSmall : (G.borderSupport A X).card ≤ 1) (hW : G.WateringWitnessOn A) :
    G.WateringWitnessOn (G.insideSupport A X) ∨ G.WateringWitnessOn (G.outsideSupport A X) := by
  classical
  rcases hW with hTheta | ⟨e,he,hloop,hneg⟩
  · obtain ⟨C,Y,hC,hCir,hUn,u,v,p,hu,hv,huv,hpv,hpn,hpe,hpY⟩ := hTheta
    have hCut := G.circuit_border_empty_of_small_border hCir hC hSmall
    have hY (w : V) (hw : w ∈ Y) : w ∈ X ↔ u ∈ X := by
      have hR := G.reachable_of_connectedOn hCir.connected hu hw
      obtain ⟨q,_,_,hq⟩ := G.exists_actual_path_of_reachable C hR
      apply G.actual_walk_stays_on_shore q (fun e he => ⟨hq e he, by simp [hCut]⟩) w
      exact q.end_mem_vertices
    have hpEnd : u ∈ X ↔ v ∈ X := (hY v hv).symm
    have not_cross := G.actual_trail_not_cross_of_same_shore hSmall p hpn (fun e he => (hpe e he).1) hpEnd
    have hpSide : ∀ x ∈ p.vertices, x ∈ X ↔ u ∈ X :=
      G.actual_walk_stays_on_shore p (fun e he => ⟨(hpe e he).1,not_cross e he⟩)
    have hcSide (e : E) (he : e ∈ C) (b : Bool) : G.vertex e b ∈ X ↔ u ∈ X := by
      apply hY
      have h := (G.mem_edgesInside.mp (hCir.inside he)).2
      cases b
      · exact h.1
      · exact h.2
    by_cases hUX : u ∈ X
    · left
      left
      have hCC : C ⊆ G.insideSupport A X := by
        intro e he
        exact Finset.mem_filter.mpr ⟨hC he,(hcSide e he false).mpr hUX,(hcSide e he true).mpr hUX⟩
      refine ⟨C,Y,hCC,hCir,hUn,u,v,p,hu,hv,huv,hpv,hpn,?_,hpY⟩
      intro e he
      exact ⟨Finset.mem_filter.mpr ⟨(hpe e he).1,
        (hpSide _ (p.end_mem_vertices_of_edge he false)).mpr hUX,
        (hpSide _ (p.end_mem_vertices_of_edge he true)).mpr hUX⟩,(hpe e he).2⟩
    · right
      left
      have hCC : C ⊆ G.outsideSupport A X := by
        intro e he
        exact Finset.mem_filter.mpr ⟨hC he,
          fun h => hUX ((hcSide e he false).mp h),
          fun h => hUX ((hcSide e he true).mp h)⟩
      refine ⟨C,Y,hCC,hCir,hUn,u,v,p,hu,hv,huv,hpv,hpn,?_,hpY⟩
      intro e he
      exact ⟨Finset.mem_filter.mpr ⟨(hpe e he).1,
        fun h => hUX ((hpSide _ (p.end_mem_vertices_of_edge he false)).mp h),
        fun h => hUX ((hpSide _ (p.end_mem_vertices_of_edge he true)).mp h)⟩,(hpe e he).2⟩
  · by_cases hv : G.vertex e false ∈ X
    · exact Or.inl (Or.inr ⟨e,Finset.mem_filter.mpr ⟨he,hv,hloop ▸ hv⟩,hloop,hneg⟩)
    · exact Or.inr (Or.inr ⟨e,Finset.mem_filter.mpr ⟨he,hv,hloop ▸ hv⟩,hloop,hneg⟩)

end Flow8.SignedGraph
