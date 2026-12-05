import Flow8.DevosSeed.LLZSignedRim

/-! The restored quotient has no loops. Positive core edges are
controlled by subcubic two-connectivity, negative ends by the ordered
boundary, and a positive bridge cannot connect two core vertices. -/
namespace Flow8.SignedGraph

open Flow8.DevosSeed.Linkage
open Flow8.DevosSeed.LinkageObstruction
open SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem loopless_of_twoConnected_subcubic {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)
    (hTwo : TwoConnected G.underlying) (hD : ∀ v, G.degree v ≤ 3)
    (hSize : ∀ x : V, ∃ y, x ≠ y) (f : E) :
    G.vertex f false ≠ G.vertex f true := by
  classical
  intro hf
  let u := G.vertex f false
  obtain ⟨v,hv⟩ := hSize u
  have firstAdj {x y : V} (p : G.underlying.Walk x y) (h : x ≠ y) :
      ∃ z, G.underlying.Adj x z ∧ z ∈ p.support := by
    cases p with
    | nil => exact (h rfl).elim
    | cons ha q =>
      exact ⟨_,ha,List.mem_cons_of_mem _ q.start_mem_support⟩
  obtain ⟨p⟩ := hTwo.connected u v
  obtain ⟨a,ha,_⟩ := firstAdj p hv
  obtain ⟨b,hbu,hba⟩ := hTwo.third u a ha.ne
  obtain ⟨q,hq⟩ := hTwo.avoidsOne a u b ha.ne hba
  obtain ⟨d,hd,hdq⟩ := firstAdj q hbu.symm
  have hda : d ≠ a := fun h => hq (h ▸ hdq)
  have hUa := ha.ne
  have hUd := hd.ne
  obtain ⟨_,e,i,hei,hea⟩ := ha
  obtain ⟨_,g,j,hgj,hgd⟩ := hd
  have heg : e ≠ g := by
    intro h
    subst g
    by_cases hB : i = j
    · subst j
      exact hda (hgd.symm.trans hea)
    · have hJ : j = !i := by cases i <;> cases j <;> simp_all
      subst j
      exact hUa (hgj.symm.trans hea)
  have hef : e ≠ f := by
    rintro rfl
    have hh : G.vertex e i = G.vertex e (!i) := by cases i <;> simpa using (by first | exact hf | exact hf.symm)
    exact hUa (hei.symm.trans (hh.trans hea))
  have hgf : g ≠ f := by
    rintro rfl
    have hh : G.vertex g j = G.vertex g (!j) := by cases j <;> simpa using (by first | exact hf | exact hf.symm)
    exact hUd (hgj.symm.trans (hh.trans hgd))
  have hA : Disjoint ({e} : Finset E) {g} := by simp [heg]
  have hB : Disjoint (({e} : Finset E) ∪ {g}) {f} := by simp [Ne.symm hef,Ne.symm hgf]
  have h := G.subgraphDegree_le_degree (({e} : Finset E) ∪ {g} ∪ {f}) u
  rw [G.subgraphDegree_union hB,G.subgraphDegree_union hA] at h
  have heP := G.subgraphDegree_pos_of_endpoint (Finset.mem_singleton_self e) i
  have hgP := G.subgraphDegree_pos_of_endpoint (Finset.mem_singleton_self g) j
  rw [hei] at heP
  rw [hgj] at hgP
  have hfP : G.subgraphDegree {f} u = 2 := by
    rw [G.single_subgraphDegree]
    simp [u,hf]
  have hh := hD u
  omega

namespace PositiveBridgeReduction

variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)
variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)
variable (M : OrderedPairMinor Q.quotient Q.PosEdges (Q.terminals F hNeg))

theorem minor_degree_le_three (v : Fin M.vertexCount) :
    (quotientBy Q.quotient M.owner M.retained).degree v ≤ 3 := by
  classical
  by_cases h : ∃ a, M.owner (Q.terminals F hNeg a) = v
  · obtain ⟨a,rfl⟩ := h
    have h := M.terminalDegree a
    omega
  · exact (M.otherDegree v (fun i hi => h ⟨i,hi⟩)).trans_le (by decide)

theorem minor_loopless (hk : 2 ≤ k) (e : ↥M.retained) :
    (quotientBy Q.quotient M.owner M.retained).vertex e false ≠
      (quotientBy Q.quotient M.owner M.retained).vertex e true := by
  have hExist (v : Fin M.vertexCount) : ∃ w, v ≠ w := by
    let i : Fin k := ⟨0,by omega⟩
    let a := M.owner (Q.terminals F hNeg (i,false))
    let b := M.owner (Q.terminals F hNeg (i,true))
    have hab : a ≠ b := fun h => Bool.false_ne_true (congrArg Prod.snd
      (Q.terminal_owner_injective F hNeg M h))
    by_cases h : v = a
    · exact ⟨b,h.trans_ne hab⟩
    · exact ⟨a,h⟩
  exact loopless_of_twoConnected_subcubic _ M.twoConnected (Q.minor_degree_le_three F hNeg M) hExist e

theorem final_quotient_loopless
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hk : 2 ≤ k) (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e)
    (e : ↥(Q.retained M)) :
    (G.supportQuotient (Q.contracted M) (Q.retained M)).vertex e false ≠
      (G.supportQuotient (Q.contracted M) (Q.retained M)).vertex e true := by
  classical
  intro he
  have heA := (Finset.mem_sdiff.mp e.property).1
  by_cases hR : e.val ∈ Q.minorKept M
  · obtain ⟨d,hd,heq⟩ := (Q.mem_minorKept M).mp hR
    let f : ↥M.retained := ⟨d,hd⟩
    have hId : Q.minorEdge M f = e := Subtype.ext heq
    rw [← hId,Q.minorEdge_vertex,Q.minorEdge_vertex] at he
    exact Q.minor_loopless F hNeg M hk f (Q.minorVertex_injective M he)
  have hh : Q.liftedOwner M (G.vertex e.val false) = Q.liftedOwner M (G.vertex e.val true) :=
    congrArg (Q.componentEquiv M) he
  by_cases h₀ : G.vertex e.val false ∈ Q.core <;> by_cases h₁ : G.vertex e.val true ∈ Q.core
  · by_cases hN : G.negative e.val
    · obtain ⟨i,hi⟩ := hAll ⟨e.val,heA⟩ hN
      have hEq (b : Bool) : Q.terminals F hNeg (i,b) =
          ⟨G.vertex e.val b,by cases b <;> assumption⟩ := by
        have hVal : (F i).val = e.val := congrArg Subtype.val hi
        have hFix : Q.owner ((G.activeGraph A).vertex (F i) b) =
            Q.owner ⟨G.vertex e.val b,Q.core_subset (by cases b <;> assumption)⟩ :=
          congrArg Q.owner (Subtype.ext (congrArg (fun d => G.vertex d b) hVal))
        exact hFix.trans (Q.fixes_core ⟨G.vertex e.val b,by cases b <;> assumption⟩)
      rw [Q.liftedOwner_core M ⟨G.vertex e.val false,h₀⟩,
        Q.liftedOwner_core M ⟨G.vertex e.val true,h₁⟩,← hEq false,← hEq true] at hh
      exact Bool.false_ne_true (congrArg Prod.snd (Q.terminal_owner_injective F hNeg M (Sum.inl.inj hh)))
    · have hNotP : e.val ∉ G.positiveCycleCore A := fun h =>
        (Finset.mem_sdiff.mp e.property).2 (Finset.mem_sdiff.mpr ⟨h,hR⟩)
      have heB : e.val ∈ G.positiveBridges A := Finset.mem_sdiff.mpr
        ⟨G.mem_positiveOn.mpr ⟨heA,hN⟩,hNotP⟩
      exact bad.loopless heA (G.eq_of_positiveBridge_reachable_between_core Q.core_conn h₀ h₁
        (G.reachable_step_of_mem _ e.val heB false))
  · rw [Q.liftedOwner_core M ⟨G.vertex e.val false,h₀⟩,Q.liftedOwner_outside M h₁] at hh
    cases hh
  · rw [Q.liftedOwner_outside M h₀,Q.liftedOwner_core M ⟨G.vertex e.val true,h₁⟩] at hh
    cases hh
  · rw [Q.liftedOwner_outside M h₀,Q.liftedOwner_outside M h₁] at hh
    exact bad.loopless heA (congrArg Subtype.val (Sum.inr.inj hh))

end PositiveBridgeReduction
end Flow8.SignedGraph
