import Flow8.DevosSeed.PortAlgebra
import Flow8.DevosSeed.Ordinary
import SeymourSixFlow.Main.GroupFlows.Interfaces
import SeymourSixFlow.Main.GraphModel.Interfaces
import Mathlib.Tactic.Abel

/-! Transporting pinned circulations through contraction of the unpinned
coordinates, including finite subsets with designated zero coordinates. -/

namespace Flow8.DevosSeed

open scoped BigOperators

variable {V E A : Type*}

noncomputable def edges (D : FiniteDirectedMultigraph V E) : Finset E :=
  D.edgeSet_finite.toFinset

@[simp] theorem mem_edges (D : FiniteDirectedMultigraph V E) (e : E) :
    e ∈ edges D ↔ e ∈ D.toGraph.edgeSet := Set.Finite.mem_toFinset _

/-- Restrict the available edge labels without changing the vertex type. -/
def restrict (D : FiniteDirectedMultigraph V E) (K : Finset E) :
    FiniteDirectedMultigraph V E where
  toGraph := D.toGraph.restrict (K : Set E)
  source := D.source
  target := D.target
  isLink_source_target := fun e he => ⟨he.2, D.isLink_source_target e he.1⟩
  edgeSet_finite := D.edgeSet_finite.inter_of_left _
  vertexSet_finite := D.vertexSet_finite

@[simp] theorem mem_restrict_edges (D : FiniteDirectedMultigraph V E)
    (K : Finset E) (e : E) :
    e ∈ edges (restrict D K) ↔ e ∈ edges D ∧ e ∈ K := by
  simp [restrict, Graph.restrict]

variable [AddCommGroup A]

/-- Sum the divergence over a prescribed shore, considering a prescribed
subset of edges. -/
noncomputable def directedCut (D : FiniteDirectedMultigraph V E) (K : Finset E)
    (f : E → A) (U : Set V) : A := by
  classical
  exact ∑ e ∈ K, ((if D.source e ∈ U then f e else 0) -
    (if D.target e ∈ U then f e else 0))

private theorem divergence_eq_cut_singleton (D : FiniteDirectedMultigraph V E)
    (f : E → A) (v : V) :
    flow_divergence D f v = directedCut D (edges D) f {v} := by
  classical
  have ho : (finite_outStar D v).toFinset = (edges D).filter (fun e => D.source e = v) := by
    ext e
    simp [mem_outStar]
  have hi : (finite_inStar D v).toFinset = (edges D).filter (fun e => D.target e = v) := by
    ext e
    simp [mem_inStar]
  unfold flow_divergence directedCut
  rw [ho,hi,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  simp only [Set.mem_singleton_iff]

private theorem directedCut_congr (D : FiniteDirectedMultigraph V E)
    (K : Finset E) (U : Set V) (f g : E → A) (h : ∀ e ∈ K, f e = g e) :
    directedCut D K f U = directedCut D K g U := by
  unfold directedCut
  exact Finset.sum_congr rfl fun e he => by rw [h e he]

private theorem sum_divergence_eq_cut (D : FiniteDirectedMultigraph V E) [Fintype V]
    (f : E → A) (U : Set V) :
    (by classical exact ∑ v : V, if v ∈ U then flow_divergence D f v else 0) =
      directedCut D (edges D) f U := by
  classical
  simp only [divergence_eq_cut_singleton, directedCut, Set.mem_singleton_iff]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hITE (v : V) :
      (if v ∈ U then
        (if D.source e = v then f e else 0) - (if D.target e = v then f e else 0)
        else 0) =
        (if v = D.source e then if D.source e ∈ U then f e else 0 else 0) -
        (if v = D.target e then if D.target e ∈ U then f e else 0 else 0) := by
    by_cases hv : v ∈ U <;> by_cases h0 : v = D.source e <;>
      by_cases h1 : v = D.target e <;> simp_all [eq_comm]
  simp only [hITE, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem contraction_divergence (D : FiniteDirectedMultigraph V E)
    (W : Set E) (T : Finset E) (hT : ∀ e, e ∈ T ↔ e ∈ edges D ∧ e ∉ W)
    (f : E → A) (x : _) :
    flow_divergence (contractEdgeSet D W) f x =
      directedCut D T f {v : V | identifyEndsMap D W v = x} := by
  classical
  have hEdges : edges (contractEdgeSet D W) = T := by
    ext e
    rw [hT, mem_edges, mem_edges, contractEdgeSet_edge_mem_iff]
  rw [divergence_eq_cut_singleton, hEdges]
  rfl

/-- A circulation remains a circulation after contracting any subset of
edges. This is the converse of the existing flow-extension theorem. -/
theorem isAFlow_contraction (D : FiniteDirectedMultigraph V E) [Fintype V]
    (W : Set E) (f : E → A) (hf : IsAFlow D f) :
    IsAFlow (contractEdgeSet D W) f := by
  classical
  have hz := (isAFlow_iff_flow_divergence_eq_zero D f).mp hf
  apply (isAFlow_iff_flow_divergence_eq_zero _ _).mpr
  intro x
  rw [contraction_divergence D W ((edges D).filter (fun e => e ∉ W))
    (fun e => Finset.mem_filter) f x]
  have h : directedCut D ((edges D).filter fun e => e ∉ W) f
        {v : V | identifyEndsMap D W v = x} =
      directedCut D (edges D) f {v : V | identifyEndsMap D W v = x} := by
    unfold directedCut
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hw : e ∈ W
    · have hsame := identifyEndsMap_source_eq_target_of_mem D W e
        ⟨(mem_edges D e).mp he,hw⟩
      by_cases ht : identifyEndsMap D W (D.target e) = x
      · have hs := hsame.trans ht
        simp [hw,hs,ht]
      · have hs : identifyEndsMap D W (D.source e) ≠ x := fun hs => ht (hsame.symm.trans hs)
        simp [hw,hs,ht]
    · simp [hw]
  rw [h, ← sum_divergence_eq_cut]
  simp [hz]

/-- Extensions of pins correspond to flows on the graph obtained by
contracting every unpinned edge. -/
theorem pins_extend_iff (D : FiniteDirectedMultigraph V E) [Fintype V]
    (T : Finset E) (hT : T ⊆ edges D) (g : E → A) :
    (∃ f, IsAFlow D f ∧ ∀ e ∈ T, f e = g e) ↔
      IsAFlow (contractEdgeSet D (T : Set E)ᶜ) g := by
  classical
  let W := (T : Set E)ᶜ
  have hEdges (e : E) : e ∈ T ↔ e ∈ edges D ∧ e ∉ W := by
    simp only [W, Set.mem_compl_iff, Finset.mem_coe, not_not]
    exact ⟨fun he => ⟨hT he,he⟩, fun he => he.2⟩
  constructor
  · rintro ⟨f,hflow,hf⟩
    change IsAFlow (contractEdgeSet D W) g
    have hc := (isAFlow_iff_flow_divergence_eq_zero _ _).mp
      (isAFlow_contraction D W f hflow)
    apply (isAFlow_iff_flow_divergence_eq_zero _ _).mpr
    intro x
    rw [contraction_divergence D W T hEdges g x]
    have hx := hc x
    rw [contraction_divergence D W T hEdges f x] at hx
    rw [← directedCut_congr D T _ f g hf]
    exact hx
  · intro hg
    obtain ⟨f,hf,hflow⟩ := exists_flow_extension D W g hg
    refine ⟨f,hflow,fun e he => hf e ?_⟩
    exact ⟨(mem_edges D e).mp (hT he), by simpa [W] using he⟩

private theorem divergence_restrict (D : FiniteDirectedMultigraph V E)
    (K : Finset E) (f : E → A) (v : V) :
    flow_divergence (restrict D K) f v =
      directedCut D (by classical exact (edges D).filter fun e => e ∈ K) f {v} := by
  classical
  have hEdges : edges (restrict D K) = (edges D).filter fun e => e ∈ K := by
    ext e
    rw [mem_restrict_edges, Finset.mem_filter]
  rw [divergence_eq_cut_singleton,hEdges]
  rfl

/-- Replacing deleted coordinates by zero gives the same balance equations
as using the restricted edge incidence set. -/
theorem isAFlow_restrict_iff (D : FiniteDirectedMultigraph V E)
    (K : Finset E) (f : E → A) :
    IsAFlow (restrict D K) f ↔
      IsAFlow D (by classical exact fun e => if e ∈ K then f e else 0) := by
  classical
  have h (v : V) : flow_divergence (restrict D K) f v =
      flow_divergence D (fun e => if e ∈ K then f e else 0) v := by
    rw [divergence_restrict, divergence_eq_cut_singleton]
    unfold directedCut
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e ∈ K <;> simp [he]
  rw [isAFlow_iff_flow_divergence_eq_zero,isAFlow_iff_flow_divergence_eq_zero]
  simp only [h]


/-- Distinct actual edges incident with the root. The pinning theorem below
uses this set at a loopless root, where it also counts its incidences. -/
noncomputable def rootStar (D : FiniteDirectedMultigraph V E) (v : V) : Finset E := by
  classical
  exact (edges D).filter fun e => D.source e = v ∨ D.target e = v

@[simp] theorem mem_rootStar (D : FiniteDirectedMultigraph V E) (v : V) (e : E) :
    e ∈ rootStar D v ↔ e ∈ edges D ∧ (D.source e = v ∨ D.target e = v) := by
  classical
  simp only [rootStar, Finset.mem_filter]

private noncomputable def rootValue (D : FiniteDirectedMultigraph V E) (v : V)
    (f : E → A) (e : E) : A := by
  classical
  exact if D.source e = v then f e else -f e

private theorem sum_rootValue_eq_divergence (D : FiniteDirectedMultigraph V E) (v : V)
    (hloop : ∀ e ∈ edges D, ¬ (D.source e = v ∧ D.target e = v)) (f : E → A) :
    (∑ e ∈ rootStar D v, rootValue D v f e) = flow_divergence D f v := by
  classical
  rw [divergence_eq_cut_singleton]
  unfold rootStar directedCut rootValue
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hs : D.source e = v <;> by_cases ht : D.target e = v
  · exact (hloop e he ⟨hs,ht⟩).elim
  all_goals simp [hs,ht]

private theorem star_cut_sameZero (D : FiniteDirectedMultigraph V E) (v : V)
    (hloop : ∀ e ∈ edges D, ¬ (D.source e = v ∧ D.target e = v))
    (hdegree : (rootStar D v).card ≤ 3)
    (p q : E → A)
    (hp : ∀ e ∈ rootStar D v, p e ≠ 0)
    (hq : ∀ e ∈ rootStar D v, q e ≠ 0)
    (hp0 : flow_divergence D p v = 0) (hq0 : flow_divergence D q v = 0)
    (U : Set V) :
    directedCut D (rootStar D v) p U = 0 ↔
      directedCut D (rootStar D v) q U = 0 := by
  classical
  let T := rootStar D v
  let O := T.filter fun e => (D.source e ∈ U) ≠ (D.target e ∈ U)
  have hO : O ⊆ T := Finset.filter_subset _ _
  have hcalc (f : E → A) :
      directedCut D T f U =
      if v ∈ U then ∑ e ∈ O, rootValue D v f e else -(∑ e ∈ O, rootValue D v f e) := by
    unfold directedCut O rootValue
    rw [Finset.sum_filter]
    by_cases hv : v ∈ U
    · rw [if_pos hv]
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨hE, hs|ht⟩ := (mem_rootStar D v e).mp he
      · by_cases hu : D.target e ∈ U <;> simp [hs,hv,hu]
      · have hs : D.source e ≠ v := fun hs => hloop e hE ⟨hs,ht⟩
        by_cases hu : D.source e ∈ U <;> simp [ht,hv,hu,hs]
    · rw [if_neg hv, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨hE, hs|ht⟩ := (mem_rootStar D v e).mp he
      · by_cases hu : D.target e ∈ U <;> simp [hs,hv,hu]
      · have hs : D.source e ≠ v := fun hs => hloop e hE ⟨hs,ht⟩
        by_cases hu : D.source e ∈ U <;> simp [ht,hv,hu,hs]
  have hz (f : E → A) (hNZ : ∀ e ∈ T, f e ≠ 0) (hzero : flow_divergence D f v = 0) :
      directedCut D T f U = 0 ↔ O = ∅ ∨ O = T := by
    have hn (e : E) (he : e ∈ T) : rootValue D v f e ≠ 0 := by
      unfold rootValue
      split <;> simpa using hNZ e he
    have ht : ∑ e ∈ T, rootValue D v f e = 0 :=
      (sum_rootValue_eq_divergence D v hloop f).trans hzero
    rw [hcalc]
    by_cases hv : v ∈ U <;> simp only [hv,ite_true,ite_false,neg_eq_zero] <;>
      exact small_zero_sum_subset_iff T O hO hdegree _ hn ht
  exact (hz p hp hp0).trans (hz q hq hq0).symm

private theorem pin_feasibility_same
    (D : FiniteDirectedMultigraph V E) [Fintype V] (v : V)
    (hloop : ∀ e ∈ edges D, ¬ (D.source e = v ∧ D.target e = v))
    (hdegree : (rootStar D v).card ≤ 3) (p q : E → A)
    (hp : ∀ e ∈ rootStar D v, p e ≠ 0) (hq : ∀ e ∈ rootStar D v, q e ≠ 0)
    (hp0 : flow_divergence D p v = 0) (hq0 : flow_divergence D q v = 0)
    (K : Finset E) (hK : rootStar D v ⊆ K) :
    (∃ f, IsAFlow (restrict D K) f ∧ ∀ e ∈ rootStar D v, f e = p e) ↔
      ∃ f, IsAFlow (restrict D K) f ∧ ∀ e ∈ rootStar D v, f e = q e := by
  classical
  let T := rootStar D v
  let H := restrict D K
  let W := (T : Set E)ᶜ
  have hT : T ⊆ edges H := fun e he => (mem_restrict_edges D K e).mpr
    ⟨((mem_rootStar D v e).mp he).1,hK he⟩
  rw [pins_extend_iff H T hT, pins_extend_iff H T hT]
  change IsAFlow (contractEdgeSet H W) p ↔ IsAFlow (contractEdgeSet H W) q
  simp only [isAFlow_iff_flow_divergence_eq_zero]
  have hE (e : E) : e ∈ T ↔ e ∈ edges H ∧ e ∉ W := by
    simp only [W, Set.mem_compl_iff, Finset.mem_coe, not_not]
    exact ⟨fun he => ⟨hT he,he⟩, fun he => he.2⟩
  simp_rw [contraction_divergence H W T hE]
  apply forall_congr'
  intro x
  change directedCut D T p {a : V | identifyEndsMap H W a = x} = 0 ↔
    directedCut D T q {a : V | identifyEndsMap H W a = x} = 0
  exact star_cut_sameZero D v hloop hdegree p q hp hq hp0 hq0 _

private def pinPred (D : FiniteDirectedMultigraph V E) (v : V) (p f : E → A) : Prop :=
  IsAFlow D f ∧ ∀ e ∈ rootStar D v, f e = p e

private theorem zero_pin_feasibility_same
    (D : FiniteDirectedMultigraph V E) [Fintype V] [Fintype E] (v : V)
    (hloop : ∀ e ∈ edges D, ¬ (D.source e = v ∧ D.target e = v))
    (hdegree : (rootStar D v).card ≤ 3) (p q : E → A)
    (hp : ∀ e ∈ rootStar D v, p e ≠ 0) (hq : ∀ e ∈ rootStar D v, q e ≠ 0)
    (hp0 : flow_divergence D p v = 0) (hq0 : flow_divergence D q v = 0) (Z : Finset E) :
    (∃ f, pinPred D v p f ∧ ∀ e ∈ Z, f e = 0) ↔
      ∃ f, pinPred D v q f ∧ ∀ e ∈ Z, f e = 0 := by
  classical
  let T := rootStar D v
  by_cases h : ∃ e ∈ T, e ∈ Z
  · obtain ⟨e,heT,heZ⟩ := h
    constructor
    · rintro ⟨f,⟨_,hf⟩,hZ⟩
      exact (hp e heT ((hf e heT).symm.trans (hZ e heZ))).elim
    · rintro ⟨f,⟨_,hf⟩,hZ⟩
      exact (hq e heT ((hf e heT).symm.trans (hZ e heZ))).elim
  let K : Finset E := Finset.univ \ Z
  have hK : T ⊆ K := fun e he => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,fun heZ => h ⟨e,he,heZ⟩⟩
  have hgen (r : E → A) :
      (∃ f, pinPred D v r f ∧ ∀ e ∈ Z, f e = 0) ↔
        ∃ f, IsAFlow (restrict D K) f ∧ ∀ e ∈ T, f e = r e := by
    constructor
    · rintro ⟨f,⟨hf,hmatch⟩,hz⟩
      refine ⟨f,(isAFlow_restrict_iff D K f).mpr ?_,hmatch⟩
      have heq : (fun e => if e ∈ K then f e else 0) = f := by
        funext e
        by_cases he : e ∈ Z <;> simp [K, he, hz]
      rwa [heq]
    · rintro ⟨f,hf,hmatch⟩
      refine ⟨fun e => if e ∈ K then f e else 0,
        ⟨(isAFlow_restrict_iff D K f).mp hf,?_⟩,?_⟩
      · intro e he
        change (if e ∈ K then f e else 0) = r e
        rw [if_pos (hK he),hmatch e he]
      · intro e he
        simp [K,he]
  rw [hgen,hgen]
  exact pin_feasibility_same D v hloop hdegree p q hp hq hp0 hq0 K hK

private theorem offset_pin (D : FiniteDirectedMultigraph V E) (v : V)
    (Z : Finset E) (p q a b f : E → A)
    (ha : pinPred D v p a ∧ ∀ e ∈ Z, a e = 0)
    (hb : pinPred D v q b ∧ ∀ e ∈ Z, b e = 0)
    (hf : pinPred D v p f ∧ ∀ e ∈ Z, f e = 0) :
    pinPred D v q (fun e => f e + -a e + b e) ∧
      ∀ e ∈ Z, f e + -a e + b e = 0 := by
  refine ⟨⟨isAFlow_add D _ _ (isAFlow_add D _ _ hf.1.1
    (isAFlow_neg D _ ha.1.1)) hb.1.1, ?_⟩, ?_⟩
  · intro e he
    change f e + -a e + b e = q e
    rw [hf.1.2 e he,ha.1.2 e he,hb.1.2 e he]
    simp
  · intro e he
    rw [hf.2 e he,ha.2 e he,hb.2 e he]
    simp

private def offsetsEquiv (D : FiniteDirectedMultigraph V E) (v : V)
    (Z : Finset E) (p q a b : E → A)
    (ha : pinPred D v p a ∧ ∀ e ∈ Z, a e = 0)
    (hb : pinPred D v q b ∧ ∀ e ∈ Z, b e = 0) :
    {f : E → A // pinPred D v p f ∧ ∀ e ∈ Z, f e = 0} ≃
      {f : E → A // pinPred D v q f ∧ ∀ e ∈ Z, f e = 0} where
    toFun := fun f => ⟨fun e => f.val e + -a e + b e, offset_pin D v Z p q a b _ ha hb f.property⟩
    invFun := fun f => ⟨fun e => f.val e + -b e + a e, offset_pin D v Z q p b a _ hb ha f.property⟩
    left_inv := fun f => Subtype.ext (funext fun e => by dsimp; abel)
    right_inv := fun f => Subtype.ext (funext fun e => by dsimp; abel)

set_option maxHeartbeats 300000 in
/-- Seymour's degree-three pinning lemma on ordinary directed multigraphs.
A loopless star may be replaced by any nonzero prescription satisfying
the balance equation at its vertex. -/
theorem root_pinning
    (D : FiniteDirectedMultigraph V E) [Fintype V] [Fintype E] [Fintype A]
    (v : V) (hloop : ∀ e ∈ edges D, ¬ (D.source e = v ∧ D.target e = v))
    (hdegree : (rootStar D v).card ≤ 3)
    (p q : E → A) (hpFlow : IsAFlow D p)
    (hp : ∀ e ∈ edges D, p e ≠ 0)
    (hq : ∀ e ∈ rootStar D v, q e ≠ 0) (hq0 : flow_divergence D q v = 0) :
    ∃ f, IsAFlow D f ∧ (∀ e ∈ edges D, f e ≠ 0) ∧
      ∀ e ∈ rootStar D v, f e = q e := by
  classical
  let T := rootStar D v
  let P := pinPred D v p
  let Q := pinPred D v q
  have hpz : ∀ e ∈ T, p e ≠ 0 := fun e he => hp e ((mem_rootStar D v e).mp he).1
  have hp0 := (isAFlow_iff_flow_divergence_eq_zero D p).mp hpFlow v
  have hcount (Z : Finset E) :
      Nat.card {f : E → A // P f ∧ ∀ e ∈ Z, f e = 0} =
        Nat.card {f : E → A // Q f ∧ ∀ e ∈ Z, f e = 0} := by
    have hfeas := zero_pin_feasibility_same D v hloop hdegree p q hpz hq hp0 hq0 Z
    by_cases hpZ : ∃ f, P f ∧ ∀ e ∈ Z, f e = 0
    · obtain ⟨a,ha⟩ := hpZ
      obtain ⟨b,hb⟩ := hfeas.mp ⟨a,ha⟩
      let hEqv := offsetsEquiv D v Z p q a b ha hb
      exact Nat.card_congr hEqv
    · have hqZ : ¬ ∃ f, Q f ∧ ∀ e ∈ Z, f e = 0 := fun h => hpZ (hfeas.mpr h)
      letI : IsEmpty {f : E → A // P f ∧ ∀ e ∈ Z, f e = 0} :=
        ⟨fun f => hpZ ⟨f.val,f.property⟩⟩
      letI : IsEmpty {f : E → A // Q f ∧ ∀ e ∈ Z, f e = 0} :=
        ⟨fun f => hqZ ⟨f.val,f.property⟩⟩
      simp only [Nat.card_of_isEmpty]
  let zeroAt (f : E → A) (e : E) : Prop := f e = 0
  have hpBase : ∃ f : E → A, P f ∧ ∀ e ∈ edges D, ¬ zeroAt f e := by
    exact ⟨p,⟨hpFlow,fun _ _ => rfl⟩,hp⟩
  have hcount' (Z : Finset E) :
      Nat.card {f : E → A // P f ∧ ∀ e ∈ Z, zeroAt f e} =
        Nat.card {f : E → A // Q f ∧ ∀ e ∈ Z, zeroAt f e} :=
    hcount Z
  have hIff :
      (∃ f : E → A, P f ∧ ∀ e ∈ edges D, ¬ zeroAt f e) ↔
        ∃ f : E → A, Q f ∧ ∀ e ∈ edges D, ¬ zeroAt f e :=
    exists_nonzero_of_zeroPatternCounts (X := E → A) (E := E)
      P Q zeroAt hcount' (edges D)
  obtain ⟨f,hpin,hfNZ⟩ := hIff.mp hpBase
  exact ⟨f,hpin.1,hfNZ,hpin.2⟩

end Flow8.DevosSeed
