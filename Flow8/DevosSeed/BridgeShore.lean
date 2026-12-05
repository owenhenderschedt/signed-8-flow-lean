import Flow8.DevosSeed.Shrubbery
import Flow8.ShoreGeometry
import Flow8.DevosSeed.SmallShoreAmbient

/-!
# A bridgeless unbalanced shore in an admissible cubic graph
This is the bridge reduction in the last step of DeVos et al. §6.3.
A smallest shore with one exit has no internal bridge, since an internal
bridge would expose a strictly smaller shore with a single exit.
-/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

/-- Inclusion-minimal shore with exactly one boundary edge. -/
def MinimalBridgeShore (S : Finset V) : Prop :=
  (G.boundary S).card = 1 ∧
    ∀ T : Finset V, T ⊂ S → (G.boundary T).card ≠ 1

theorem exists_minimalBridgeShore (h : ∃ S : Finset V, (G.boundary S).card = 1) :
    ∃ S, G.MinimalBridgeShore S := by
  classical
  let A : Set (Finset V) := {S | (G.boundary S).card = 1}
  obtain ⟨S,hS⟩ := A.toFinite.exists_minimal (show A.Nonempty from h)
  exact ⟨S,hS.prop,fun T hlt ht => hS.not_lt ht hlt⟩

private theorem nonempty_of_boundary_one {S : Finset V} (h : (G.boundary S).card = 1) :
    S.Nonempty := by
  classical
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  simp [he,boundary] at h

private theorem proper_of_boundary_one {S : Finset V} (h : (G.boundary S).card = 1) :
    S ≠ Finset.univ := by
  classical
  intro ha
  simp [ha,boundary] at h

theorem minimalBridgeShore_connected {S : Finset V}
    (hconn : G.underlying.Connected) (hS : G.MinimalBridgeShore S) :
    (G.induced S).Connected := by
  classical
  have hSn := G.nonempty_of_boundary_one hS.1
  have hSp := G.proper_of_boundary_one hS.1
  obtain ⟨u,hu⟩ := hSn
  obtain ⟨C,hC⟩ := G.componentPart_cover hu
  let T := G.componentPart S C
  have hTS : T ⊆ S := G.componentPart_subset S C
  have hEq : T = S := by
    by_contra hne
    have hTn : T.Nonempty := ⟨u,hC⟩
    have hTp : T ≠ Finset.univ := by
      intro h
      exact hSp (Finset.eq_univ_of_forall (fun v => hTS (h.symm ▸ Finset.mem_univ v)))
    have hlo := G.boundary_card_pos_of_connected hconn hTn hTp
    have hhi := Finset.card_le_card (G.boundary_componentPart_subset S C)
    change (G.boundary T).card ≤ (G.boundary S).card at hhi
    exact hS.2 T (Finset.ssubset_iff_subset_ne.mpr ⟨hTS,hne⟩)
      (by have h := hS.1; omega)
  rw [← hEq]
  exact G.componentPart_connected S C

theorem minimalBridgeShore_no_internal_bridge {S : Finset V}
    (hconn : G.underlying.Connected) (hS : G.MinimalBridgeShore S) :
    ∀ T : Finset (LeftShore S), ((G.leftShoreGraph S).boundary T).card ≠ 1 := by
  classical
  intro T ht
  let U : Finset V := T.map (Function.Embedding.subtype _)
  let W := S \ U
  have hUN : U.Nonempty := by
    have hTN := (G.leftShoreGraph S).nonempty_of_boundary_one ht
    exact hTN.map
  have hUS : U ⊆ S := by
    intro u hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hu
    exact a.property
  have hUneq : U ≠ S := by
    intro he
    have hp := (G.leftShoreGraph S).proper_of_boundary_one ht
    apply hp
    apply Finset.eq_univ_of_forall
    intro v
    have hv : v.val ∈ U := he.symm ▸ v.property
    obtain ⟨v',hv',he'⟩ := Finset.mem_map.mp hv
    exact (Subtype.ext he') ▸ hv'
  have hU : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hUS,hUneq⟩
  have hWN : W.Nonempty := Finset.sdiff_nonempty.mpr
    (fun h => hUneq (Finset.Subset.antisymm hUS h))
  have hW : W ⊂ S := Finset.sdiff_ssubset hUS hUN
  have hdisj : Disjoint U W := Finset.disjoint_left.mpr
    (fun _ hu hw => (Finset.mem_sdiff.mp hw).2 hu)
  have hm := congrArg Finset.card (G.leftShoreGraph_boundary_map T)
  rw [Finset.card_map] at hm
  change ((G.leftShoreGraph S).boundary T).card = ((G.boundary U) ∩ (G.boundary W)).card at hm
  have he := G.cut_union_card U W hdisj
  have hunion : U ∪ W = S := Finset.union_sdiff_of_subset hUS
  rw [hunion, hS.1, ← hm, ht] at he
  have hp : S ≠ Finset.univ := G.proper_of_boundary_one hS.1
  have properOfSub (Y : Finset V) (hY : Y ⊆ S) : Y ≠ Finset.univ := by
    intro h
    exact hp (Finset.eq_univ_of_forall (fun v => hY (h.symm ▸ Finset.mem_univ v)))
  have h₁ := G.boundary_card_pos_of_connected hconn hUN (properOfSub U hUS)
  have h₂ := G.boundary_card_pos_of_connected hconn hWN (properOfSub W hW.le)
  have hn₁ := hS.2 U hU
  have hn₂ := hS.2 W hW
  omega

theorem bridgeShore_unbalanced {S : Finset V} (h : (G.boundary S).card = 1)
    (hA : G.FlowAdmissible) :
    ¬ G.BalancedOn (G.edgesInside Finset.univ S) := by
  classical
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
  rintro ⟨s,hs,hbal⟩
  apply G.not_switch_positive_single he hA
  refine ⟨s,fun v _ => hs v,?_⟩
  intro f hf0 hf1
  exact hbal f (G.mem_edgesInside.mpr ⟨Finset.mem_univ _,hf0,hf1⟩)

/-- For a cubic graph the total internal degree deficit of a shore is
exactly its number of boundary edges. The summands are natural numbers. -/
theorem shore_internal_deficit (hc : G.Cubic) (S : Finset V) :
    (∑ v ∈ S, (3 - G.subgraphDegree (G.edgesInside Finset.univ S) v)) = (G.boundary S).card := by
  classical
  let A := G.edgesInside Finset.univ S
  have hd (v : V) : G.subgraphDegree A v ≤ 3 := by
    have hh := G.subgraphDegree_mono (Finset.subset_univ A) v
    rwa [G.subgraphDegree_univ,hc v] at hh
  have hbd : G.boundaryOn Finset.univ S = G.boundary S := by
    ext e
    simp [G.mem_boundaryOn,G.mem_boundary_iff]
  have hfull := G.sum_subgraphDegree_eq_inside_boundary Finset.univ S
  rw [hbd] at hfull
  have hcu (v : V) : G.subgraphDegree Finset.univ v = 3 :=
    (G.subgraphDegree_univ v).trans (hc v)
  simp only [hcu,Finset.sum_const,nsmul_eq_mul] at hfull
  change S.card * 3 = 2 * A.card + (G.boundary S).card at hfull
  have hInside : G.edgesInside A S = A := by
    ext e
    constructor
    · exact fun h => (G.mem_edgesInside.mp h).1
    · intro he
      exact G.mem_edgesInside.mpr ⟨he,(G.mem_edgesInside.mp he).2⟩
  have hEmpty : G.boundaryOn A S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hA,hb⟩ := G.mem_boundaryOn.mp he
    have hi := (G.mem_edgesInside.mp hA).2
    exact hb (propext ⟨fun _ => hi.2, fun _ => hi.1⟩)
  have hc' := G.sum_subgraphDegree_eq_inside_boundary A S
  rw [hInside,hEmpty,Finset.card_empty,add_zero] at hc'
  have htotal : (∑ v ∈ S, (3 - G.subgraphDegree A v)) +
      (∑ v ∈ S, G.subgraphDegree A v) = S.card * 3 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ v ∈ S, 3 := Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hd v))
      _ = _ := by simp
  change (∑ v ∈ S, (3 - G.subgraphDegree A v)) = (G.boundary S).card
  omega

/-- At most one vertex of a shore with at most one exit can fail to retain
all three incidences. All other vertices, and every vertex with no exit at
all, are still cubic in the interior support. -/
theorem shore_internal_degrees (hc : G.Cubic) (S : Finset V)
    (hcut : (G.boundary S).card ≤ 1) :
    (∀ v ∈ S, 2 ≤ G.subgraphDegree (G.edgesInside Finset.univ S) v) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        G.subgraphDegree (G.edgesInside Finset.univ S) u = 3 ∨
        G.subgraphDegree (G.edgesInside Finset.univ S) v = 3 := by
  classical
  let A := G.edgesInside Finset.univ S
  let q (v : V) := 3 - G.subgraphDegree A v
  have hQ : ∑ v ∈ S, q v = (G.boundary S).card := G.shore_internal_deficit hc S
  have hdeg (v : V) : G.subgraphDegree A v ≤ 3 := by
    have hh := G.subgraphDegree_mono (Finset.subset_univ A) v
    rwa [G.subgraphDegree_univ,hc v] at hh
  constructor
  · intro u hu
    have huQ := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hu
    have hdu := hdeg u
    change 3 - G.subgraphDegree A u ≤ ∑ v ∈ S, q v at huQ
    change 2 ≤ G.subgraphDegree A u
    omega
  · intro u hu v hv hne
    have hsub : ({u,v} : Finset V) ⊆ S := by
      intro t ht
      rcases Finset.mem_insert.mp ht with he | he
      · exact he.symm ▸ hu
      · exact (Finset.mem_singleton.mp he).symm ▸ hv
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := q) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simp [hne]),Finset.sum_singleton,hQ] at hsum
    have hdu := hdeg u
    have hdv := hdeg v
    change 3 - G.subgraphDegree A u + (3 - G.subgraphDegree A v) ≤
      (G.boundary S).card at hsum
    change G.subgraphDegree A u = 3 ∨ G.subgraphDegree A v = 3
    omega

/-- A connected admissible cubic graph that is unbalanced contains an
unbalanced, bridgeless, connected induced shore with at most one exit. -/
theorem exists_unbalanced_bridgeless_shore
    (hconn : G.underlying.Connected) (hcub : G.Cubic) (hA : G.FlowAdmissible)
    (hu : ¬ G.BalancedOn Finset.univ) :
    ∃ S : Finset V, S.Nonempty ∧ (G.boundary S).card ≤ 1 ∧
      (G.leftShoreGraph S).underlying.Connected ∧
      (∀ T : Finset (LeftShore S), ((G.leftShoreGraph S).boundary T).card ≠ 1) ∧
      (¬ G.BalancedOn (G.edgesInside Finset.univ S)) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        G.subgraphDegree (G.edgesInside Finset.univ S) u = 3 ∨
        G.subgraphDegree (G.edgesInside Finset.univ S) v = 3) := by
  classical
  by_cases h : ∃ S : Finset V, (G.boundary S).card = 1
  · obtain ⟨S,hS⟩ := G.exists_minimalBridgeShore h
    have hle : (G.boundary S).card ≤ 1 := hS.1.le
    refine ⟨S,G.nonempty_of_boundary_one hS.1,hle,?_,
      G.minimalBridgeShore_no_internal_bridge hconn hS,
      G.bridgeShore_unbalanced hS.1 hA, (G.shore_internal_degrees hcub S hle).2⟩
    rw [G.underlying_leftShoreGraph]
    exact G.minimalBridgeShore_connected hconn hS
  · let S : Finset V := Finset.univ
    have hSn : S.Nonempty := by
      obtain ⟨v⟩ := hconn.nonempty
      exact ⟨v,Finset.mem_univ _⟩
    have hz : (G.boundary S).card = 0 := by simp [S,boundary]
    have hl : (G.boundary S).card ≤ 1 := hz ▸ Nat.zero_le 1
    have hAll : G.edgesInside Finset.univ S = Finset.univ := by
      ext e
      simp [S]
    refine ⟨S,hSn,hl,?_,?_,by rwa [hAll],(G.shore_internal_degrees hcub S hl).2⟩
    · rw [G.underlying_leftShoreGraph]
      let emb : G.underlying →g G.induced S :=
        { toFun := fun v => ⟨v,Finset.mem_univ _⟩
          map_rel' := id }
      exact hconn.map emb (fun v => ⟨v.val,Subtype.ext rfl⟩)
    · intro T ht
      let U : Finset V := T.map (Function.Embedding.subtype _)
      let W := S \ U
      have hm := congrArg Finset.card (G.leftShoreGraph_boundary_map T)
      rw [Finset.card_map] at hm
      change ((G.leftShoreGraph S).boundary T).card = ((G.boundary U) ∩ (G.boundary W)).card at hm
      have hEq : G.boundary U = G.boundary W := by
        ext e
        simp only [G.mem_boundary_iff, W,S,Finset.mem_sdiff,Finset.mem_univ,true_and]
        by_cases h₀ : G.vertex e false ∈ U <;> by_cases h₁ : G.vertex e true ∈ U <;> simp [h₀,h₁]
      rw [hEq,Finset.inter_self,ht] at hm
      exact h ⟨W,hm.symm⟩

end Flow8.SignedGraph
