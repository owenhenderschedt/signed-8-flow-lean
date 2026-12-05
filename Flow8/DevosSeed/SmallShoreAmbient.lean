import Flow8.DevosSeed.SmallShore
import Flow8.DevosSeed.Shrubbery
import Flow8.DevosSeed.ReductionSwitch
import Flow8.DevosSeed.ReductionContract

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

section Reindex

variable {V E W F : Type*} [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]
variable (G : SignedGraph V E)

/-- Reindexing preserves a modular-six seed and precisely its balance
parity. The new labels do not affect either of the signed incidences. -/
theorem hasBalancedModSix_reindex_iff (v : V ≃ W) (e : E ≃ F) :
    (G.reindex v e).HasBalancedModSix ↔ G.HasBalancedModSix := by
  constructor
  · rintro ⟨y,hy,hyNet,hyBal⟩
    let x := y ∘ e
    have heq : x ∘ e.symm = y := by funext a; simp [x,Function.comp_def]
    refine ⟨x,fun a => hy (e a),fun u => ?_,?_⟩
    · rw [← G.net_reindex v e x,heq]
      exact hyNet (v u)
    · have hcard := Nat.card_congr (Equiv.subtypeEquiv
        (p := fun a : E => G.negative a ∧ Odd (x a))
        (q := fun a : F => (G.reindex v e).negative a ∧ Odd (y a))
        e (fun a => by simp [negative,reindex,x,Function.comp_def]))
      exact hcard.symm ▸ hyBal
  · rintro ⟨x,hx,hxNet,hxBal⟩
    let y := x ∘ e.symm
    refine ⟨y,fun a => hx (e.symm a),fun u => ?_,?_⟩
    · obtain ⟨t,rfl⟩ := v.surjective u
      rw [G.net_reindex]
      exact hxNet t
    · have hcard := Nat.card_congr (Equiv.subtypeEquiv
        (p := fun a : E => G.negative a ∧ Odd (x a))
        (q := fun a : F => (G.reindex v e).negative a ∧ Odd (y a))
        e (fun a => by simp [negative,reindex,y,Function.comp_def]))
      exact hcard ▸ hxBal

end Reindex

section Chart

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E) (S : Finset V) (A : Finset E)
variable (hA : A ⊆ G.edgesInside A S)

/-- Specialize the contraction/cap diagram to an explicit ambient shore
and an explicit subset of its internal edges. -/
def smallShoreChart : DevosSeed.SmallShore (LeftShore S) (RightShore S) (↥A) (RetainedEdges A) where
  inside :=
    { vertex := fun e b => ⟨G.vertex e.val b, by
        rcases G.mem_edgesInside.mp (hA e.property) with ⟨_,h0,h1⟩
        cases b <;> assumption⟩
      outward := fun e b => G.outward e.val b }
  retained :=
    { vertex := fun e b => (shoreVertices S).symm (G.vertex e.val b)
      outward := fun e b => G.outward e.val b }

local notation "X_" => G.smallShoreChart S A hA

private theorem graph_fields_eq {W F : Type*} (K H : SignedGraph W F)
    (hv : K.vertex = H.vertex) (ho : K.outward = H.outward) : K = H := by
  cases K
  cases H
  simp_all

private abbrev splitEdges : (↥A) ⊕ RetainedEdges A ≃ E := Equiv.sumCompl (· ∈ A)

theorem smallShore_reindex_original :
    (X_).original.reindex (shoreVertices S) (splitEdges A) = G := by
  apply graph_fields_eq
  · funext e b
    obtain ⟨q,rfl⟩ := (splitEdges A).surjective e
    simp only [reindex, Equiv.symm_apply_apply]
    rcases q with q | q
    · rfl
    · exact (shoreVertices S).apply_symm_apply _
  · funext e b
    obtain ⟨q,rfl⟩ := (splitEdges A).surjective e
    simp only [reindex, Equiv.symm_apply_apply]
    cases q <;> rfl

theorem smallShore_original_admissible_iff : (X_).original.FlowAdmissible ↔ G.FlowAdmissible := by
  rw [← (X_).original.flowAdmissible_reindex_iff (shoreVertices S) (splitEdges A)]
  rw [G.smallShore_reindex_original S A hA]

theorem smallShore_original_modSix_iff :
    (X_).original.HasBalancedModSix ↔ G.HasBalancedModSix := by
  rw [← (X_).original.hasBalancedModSix_reindex_iff (shoreVertices S) (splitEdges A)]
  rw [G.smallShore_reindex_original S A hA]

theorem smallShore_compressed_eq :
    (X_).compressed = G.contractPositive (collapseShore S) A := by
  apply graph_fields_eq
  · funext e b
    by_cases he : G.vertex e.val b ∈ S
    · change ((Equiv.sumCompl (· ∈ S)).symm (G.vertex e.val b)).elim
          (fun _ => none) some = collapseShore S (G.vertex e.val b)
      rw [Equiv.sumCompl_symm_apply_of_pos he]
      simp [collapseShore, he]
    · change ((Equiv.sumCompl (· ∈ S)).symm (G.vertex e.val b)).elim
          (fun _ => none) some = collapseShore S (G.vertex e.val b)
      rw [Equiv.sumCompl_symm_apply_of_neg he]
      simp [collapseShore,he]
  · rfl

theorem smallShore_inside_positive (hpos : ∀ e ∈ A, ¬ G.negative e) :
    ∀ e, ¬ (X_).inside.negative e := fun e => hpos e e.property

theorem smallShore_inside_connected (hconn : G.ConnectedOn A S) :
    (X_).inside.underlying.Connected := by
  suffices heq : (X_).inside.underlying =
      (G.underlyingOn (↑A : Set E)).induce (↑S : Set V) by
    rw [heq]
    exact hconn
  ext u v
  constructor
  · rintro ⟨hn,e,b,hu,hv⟩
    exact ⟨fun h => hn (Subtype.ext h), e.val,e.property,b,congrArg Subtype.val hu,congrArg Subtype.val hv⟩
  · rintro ⟨hn,e,he,b,hu,hv⟩
    exact ⟨fun h => hn (congrArg Subtype.val h),⟨e,he⟩,b,Subtype.ext hu,Subtype.ext hv⟩

private def liftIncidence : Incidence (RetainedEdges A) ↪ Incidence E where
  toFun a := (a.1.val,a.2)
  inj' := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : Incidence E => p.2) h)

theorem smallShore_compressed_degree_some (v : RightShore S) :
    (X_).compressed.degree (some v) = G.degree v.val := by
  classical
  rw [G.smallShore_compressed_eq S A hA]
  let a := liftIncidence A
  have heq : ((Finset.univ : Finset (Incidence (RetainedEdges A))).filter
      (fun e => (G.contractPositive (collapseShore S) A).atVertex e = some v)).map a =
      (Finset.univ : Finset (Incidence E)).filter (fun e => G.atVertex e = v.val) := by
    ext e
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨d,h,rfl⟩
      exact (collapseShore_eq_some S _ v).mp h
    · intro h
      have hr : e.1 ∉ A := by
        intro he
        have hIn := G.mem_edgesInside.mp (hA he)
        have hin : G.atVertex e ∈ S := by
          rcases e with ⟨d,b⟩
          cases b
          · exact hIn.2.1
          · exact hIn.2.2
        exact v.property (h ▸ hin)
      exact ⟨(⟨e.1,hr⟩,e.2), (collapseShore_eq_some S _ v).mpr h,rfl⟩
  unfold degree
  rw [← heq, Finset.card_map]

private theorem subgraphDegree_sum_as_card (B : Finset E) :
    ∑ v ∈ S, G.subgraphDegree B v =
      ((B.product (Finset.univ : Finset Bool)).filter
        (fun a => G.atVertex a ∈ S)).card := by
  classical
  simp only [subgraphDegree,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_ite_eq S (G.atVertex a) (fun _ => 1)

theorem smallShore_compressed_degree_none :
    (X_).compressed.degree none =
      (G.boundary S).card + 2 * ((G.edgesInside Finset.univ S) \ A).card := by
  classical
  rw [G.smallShore_compressed_eq S A hA]
  let B : Finset E := Finset.univ \ A
  let lift := liftIncidence A
  have heq : ((Finset.univ : Finset (Incidence (RetainedEdges A))).filter
      (fun e => (G.contractPositive (collapseShore S) A).atVertex e = none)).map lift =
      (B.product (Finset.univ : Finset Bool)).filter (fun e => G.atVertex e ∈ S) := by
    ext e
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.product_eq_sprod, Finset.mem_product, and_true, B, Finset.mem_sdiff]
    constructor
    · rintro ⟨d,h,rfl⟩
      exact ⟨d.1.property, (collapseShore_eq_none S _).mp h⟩
    · rintro ⟨hd,hv⟩
      exact ⟨(⟨e.1,hd⟩, e.2), (collapseShore_eq_none S _).mpr hv,rfl⟩
  have hInside : G.edgesInside B S = (G.edgesInside Finset.univ S) \ A := by
    ext e
    simp only [G.mem_edgesInside, B, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hBoundary : G.boundaryOn B S = G.boundary S := by
    ext e
    simp only [G.mem_boundaryOn, G.mem_boundary_iff, B,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    intro h
    have hm := G.mem_edgesInside.mp (hA h)
    exact hc (propext ⟨fun _ => hm.2.2,fun _ => hm.2.1⟩)
  unfold degree
  rw [← Finset.card_map lift, heq, ← G.subgraphDegree_sum_as_card S B,
    G.sum_subgraphDegree_eq_inside_boundary, hInside, hBoundary]
  exact Nat.add_comm _ _

theorem smallShore_ports_card :
    Fintype.card (X_).Port =
      (G.boundary S).card + 2 * ((G.edgesInside Finset.univ S) \ A).card := by
  rw [← (X_).compressed_degree_none, G.smallShore_compressed_degree_none S A hA]

end Chart

end Flow8.SignedGraph
