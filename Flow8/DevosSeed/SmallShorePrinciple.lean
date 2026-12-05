import Flow8.DevosSeed.SmallShoreAmbient
import Flow8.DevosSeed.Ordinary
import Flow8.ShoreGeometry

namespace Flow8.DevosSeed

open scoped BigOperators

universe u

/-- Interface for the ordinary star-pinning lemma (DeVos et al., Lemma 6.5).
Only the product group of order six and a root of degree at most three are
used by the small-shore reduction. -/
def OrdinaryStarExtension : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E),
    (∀ e, ¬ G.negative e) →
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (G.boundary S).card) →
    ∀ (v : V), G.degree v ≤ 3 →
      (∀ e, ¬ (G.vertex e false = v ∧ G.vertex e true = v)) →
      ∀ (prescribed : E → SmallShore.TwoThree),
        (∀ e, G.vertex e false = v ∨ G.vertex e true = v → prescribed e ≠ 0) →
        G.modularNet prescribed v = 0 →
        ∃ f : E → SmallShore.TwoThree,
          (∀ e, f e ≠ 0) ∧ (∀ w, G.modularNet f w = 0) ∧
          (∀ e, G.vertex e false = v ∨ G.vertex e true = v → f e = prescribed e)

/-- Input for the induction. The contracted graph is cubic except possibly
at its new vertex, which has two or three incidences. -/
def SmallerNearCubicModSix (n : ℕ) : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    Fintype.card E < n → G.underlying.Connected → G.FlowAdmissible →
    ∀ v : V, (G.degree v = 2 ∨ G.degree v = 3) →
      (∀ w, w ≠ v → G.degree w = 3) → G.HasBalancedModSix

namespace SmallShore

variable {L R I O : Type u} [Fintype L] [Fintype I] [Fintype O]
variable [DecidableEq L] [DecidableEq R]
variable (X : SmallShore L R I O)

/-- The only part of ordinary flow theory needed for replacing the shore
is a degree-at-most-three star with a prescribed circulation. -/
theorem lift_of_starThree (hStar : OrdinaryStarExtension.{u})
    [Nonempty X.Port] (hnum : Fintype.card X.Port ≤ 3)
    (hpos : ∀ e, ¬ X.inside.negative e)
    (hconn : X.inside.underlying.Connected)
    (hadm : X.original.FlowAdmissible)
    (hcomp : X.compressed.HasBalancedModSix) :
    X.original.HasBalancedModSix := by
  classical
  apply X.original.balanced_mod_six_iff_two_three.mpr
  apply X.lift_cap_balancedTwoThree hpos (X.compressed.balanced_mod_six_iff_two_three.mp hcomp)
  intro g hn hzero
  have hpres (e : I ⊕ X.Port)
      (he : X.cap.vertex e false = none ∨ X.cap.vertex e true = none) :
      X.capPrescription g e ≠ 0 := by
    rcases e with e | e
    · simp [cap] at he
    · exact hn e.val.1
  have hcard : X.cap.degree none ≤ 3 := X.cap_degree_none.trans_le hnum
  obtain ⟨f,hf,hfNet,hmatch⟩ :=
    hStar (Option L) (I ⊕ X.Port) X.cap (X.cap_positive hpos)
      (X.cap_two_cut hpos hconn hadm) none hcard X.root_no_loop
      (X.capPrescription g) hpres (X.capPrescription_conserved g hzero)
  exact ⟨f,hf,hfNet,fun p => hmatch (.inr p) (Or.inr (X.root_ends p))⟩

end SmallShore
end Flow8.DevosSeed

namespace Flow8.SignedGraph

open DevosSeed
open scoped BigOperators

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

private theorem positive_admissible_hasBalancedModSix
    (hconn : G.underlying.Connected) (hA : G.FlowAdmissible)
    (hpos : ∀ e, ¬ G.negative e) : G.HasBalancedModSix := by
  classical
  apply G.hasBalancedModSix_of_positive_twoEdgeConnected hpos
  intro S hs hpr
  have h1 := G.boundary_card_pos_of_connected hconn hs hpr
  have hNo : (G.boundary S).card ≠ 1 := by
    intro hz
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp hz
    apply G.not_switch_positive_single he hA
    refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, ?_⟩
    intro e _ _
    simp only [one_mul]
    have h := G.sign_flip_of_positive hpos e false
    simp only [Bool.not_false] at h
    rw [h]
    simp
  omega

/-- Part (II) of the reduction to cubic shrubberies. Failure of the
positive-shore density inequality lets us contract the positive core
and restore it using an ordinary modular flow with the ports fixed. -/
theorem smallShore_density_of_smaller
    (hStar : OrdinaryStarExtension.{u})
    (hih : SmallerNearCubicModSix.{u} (Fintype.card E))
    (hconn : G.underlying.Connected)
    (hcub : G.Cubic) (hA : G.FlowAdmissible) (hfail : ¬ G.HasBalancedModSix)
    (B : Finset E) (S : Finset V) (s : V → ℤ)
    (hB : B ⊆ G.edgesInside Finset.univ S)
    (hBc : G.ConnectedOn B S) (hS : 2 ≤ S.card)
    (hs : ∀ v, s v = 1 ∨ s v = -1) (hcompat : ∀ e ∈ B, G.compatible s e) :
    2 * (G.compatibleInside Finset.univ S s).card + 4 ≤ 3 * S.card := by
  classical
  by_contra hbad
  let K := G.switchBy s
  let A := G.compatibleInside Finset.univ S s
  have hIn : A ⊆ K.edgesInside A S := by
    intro e he
    have hi := G.mem_edgesInside.mp (Finset.mem_filter.mp he).1
    exact K.mem_edgesInside.mpr ⟨he,hi.2⟩
  let X := K.smallShoreChart S A hIn
  have hAd : K.FlowAdmissible := (G.flowAdmissible_switchBy_iff s hs).mpr hA
  have hXAd : X.original.FlowAdmissible := (K.smallShore_original_admissible_iff S A hIn).mpr hAd
  have hpos (e : E) (he : e ∈ A) : ¬ K.negative e :=
    (G.compatible_iff_switchBy_positive s hs e).mp (Finset.mem_filter.mp he).2
  have hXPos := K.smallShore_inside_positive S A hIn hpos
  have hAB : B ⊆ A := fun e he => Finset.mem_filter.mpr ⟨hB he,hcompat e he⟩
  have hKC : K.ConnectedOn A S := by
    let inc : ((G.underlyingOn (↑B : Set E)).induce (↑S : Set V)) →g
        ((K.underlyingOn (↑A : Set E)).induce (↑S : Set V)) :=
      { toFun := id
        map_rel' := by
          rintro u v ⟨hn,e,he,b,hu,hv⟩
          exact ⟨hn,e,hAB he,b,hu,hv⟩ }
    exact hBc.map inc Function.surjective_id
  have hXCon := K.smallShore_inside_connected S A hIn hKC
  have htK : K.underlying.Connected := hconn
  have hCubK : K.Cubic := hcub
  have hmass := G.sum_subgraphDegree_eq_inside_boundary Finset.univ S
  have hd : (∑ v ∈ S, G.subgraphDegree Finset.univ v) = 3 * S.card := by
    have hdeg (v : V) : G.degree v = 3 := hcub v
    simp [G.subgraphDegree_univ,hdeg,Nat.mul_comm]
  have hbd : G.boundaryOn Finset.univ S = G.boundary S := by
    ext e
    simp [G.mem_boundaryOn,G.mem_boundary_iff]
  have hdi : K.edgesInside Finset.univ S \ A = G.incompatibleInside Finset.univ S s := by
    ext e
    have heq : K.edgesInside Finset.univ S = G.edgesInside Finset.univ S := rfl
    rw [heq]
    simp only [A,compatibleInside,incompatibleInside,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  have hpar := G.compatibleInside_card_add_incompatibleInside Finset.univ S s
  have hnum : Fintype.card X.Port =
      (G.boundary S).card + 2 * (G.incompatibleInside Finset.univ S s).card := by
    change Fintype.card (K.smallShoreChart S A hIn).Port = _
    rw [K.smallShore_ports_card S A hIn, hdi]
    rfl
  have hupper : Fintype.card X.Port ≤ 3 := by
    rw [hd,hbd] at hmass
    change ¬ 2 * A.card + 4 ≤ 3 * S.card at hbad
    change A.card + (G.incompatibleInside Finset.univ S s).card =
      (G.edgesInside Finset.univ S).card at hpar
    omega
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  apply hfail
  apply (G.hasBalancedModSix_switchBy_iff s hs).mp
  by_cases hn : Fintype.card X.Port = 0
  · have hSu : S = Finset.univ := by
      by_contra hp
      have hh := G.boundary_card_pos_of_connected hconn hSnon hp
      omega
    have hEmpty : K.edgesInside Finset.univ S \ A = ∅ := by
      have hr : (G.incompatibleInside Finset.univ S s).card = 0 := by omega
      rw [hdi]
      exact Finset.card_eq_zero.mp hr
    have hAll (e : E) : e ∈ A := by
      by_contra he
      have he' : e ∈ K.edgesInside Finset.univ S := by simp [hSu]
      have hF : e ∈ K.edgesInside Finset.univ S \ A := Finset.mem_sdiff.mpr ⟨he',he⟩
      rw [hEmpty] at hF
      exact Finset.notMem_empty e hF
    exact K.positive_admissible_hasBalancedModSix htK hAd (fun e => hpos e (hAll e))
  have hnot1 : Fintype.card X.Port ≠ 1 := by
    intro he
    have he' : X.cap.degree none = 1 := X.cap_degree_none.trans he
    have hcut := X.cap.boundary_singleton_of_degree_one none he'
    exact X.cap_no_one_cut hXPos hXAd {none} hcut
  letI : Nonempty X.Port := Fintype.card_pos_iff.mp (by omega)
  apply (K.smallShore_original_modSix_iff S A hIn).mp
  apply X.lift_of_starThree hStar hupper hXPos hXCon hXAd
  have hcompEq : X.compressed = K.contractPositive (collapseShore S) A :=
    K.smallShore_compressed_eq S A hIn
  have hConnComp : X.compressed.underlying.Connected := by
    rw [hcompEq]
    apply K.connected_contract (collapseShore S) A _ (collapseShore_surjective hSnon) htK
    intro e he
    have hi := K.mem_edgesInside.mp (hIn he)
    rw [(collapseShore_eq_none S _).mpr hi.2.1, (collapseShore_eq_none S _).mpr hi.2.2]
  have hfewer : Fintype.card (RetainedEdges A) < Fintype.card E := by
    have hleft : 1 < Fintype.card (LeftShore S) := by
      rw [Fintype.card_coe]
      omega
    letI : Nontrivial (LeftShore S) := Fintype.one_lt_card_iff_nontrivial.mp hleft
    obtain ⟨v,w,hn⟩ := exists_pair_ne (LeftShore S)
    obtain ⟨p⟩ := hXCon.preconnected v w
    have hnon : 0 < Fintype.card (↥A) := by
      cases p with
      | nil => exact (hn rfl).elim
      | cons adj _ =>
        obtain ⟨_,e,_,_,_⟩ := adj
        exact Fintype.card_pos_iff.mpr ⟨e⟩
    let eq : (↥A) ⊕ RetainedEdges A ≃ E := Equiv.sumCompl (· ∈ A)
    have he : Fintype.card (↥A) + Fintype.card (RetainedEdges A) = Fintype.card E := by
      simpa only [Fintype.card_sum] using (Fintype.card_congr eq)
    omega
  have hroot : X.compressed.degree none = 2 ∨ X.compressed.degree none = 3 := by
    rw [X.compressed_degree_none]
    omega
  apply hih (Option (RightShore S)) (RetainedEdges A) X.compressed
    hfewer hConnComp (X.compressed_admissible hXPos hXAd) none hroot
  rintro (v | v) hv
  · exact (hv rfl).elim
  · exact (K.smallShore_compressed_degree_some S A hIn v).trans (hCubK v.val)

end Flow8.SignedGraph
