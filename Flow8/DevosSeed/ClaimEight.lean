import Flow8.DevosSeed.ClaimEightLast
import Flow8.DevosSeed.ClaimThree
import Flow8.DevosSeed.LinkageK23Base

/-! Claim 8 of the shrubbery proof. The only external graph argument in
this file is stated as the degree-two Watkins--Mesner principle. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage

set_option linter.unusedSectionVars false

universe u

/-- Exact crossing-edge version of Watkins--Mesner with degree-two marks,
in the special subcubic form needed by Claim 8. -/
def DegreeTwoK23Theorem : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (B : Finset E) (X : Finset V),
    (∀ e ∈ B, ∀ b, G.vertex e b ∈ X) →
    (∀ S ⊂ X, S.Nonempty → 2 ≤ (G.boundaryOn B S).card) →
    (∀ e ∈ B, G.vertex e false ≠ G.vertex e true) →
    (∀ v, G.subgraphDegree B v ≤ 3) →
    ∀ (t : Fin 3 → V), Function.Injective t → (∀ i, G.subgraphDegree B (t i) = 2) →
      (¬ ∃ C ⊆ B, ∃ Y, G.CircuitOn C Y ∧ ∀ j, t j ∈ Y) →
      Nonempty (G.K23LayoutOn B t)

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

namespace K23On

variable {G} {B : Finset E} {X : Finset V}

noncomputable def ofLayout (hEnds : ∀ e ∈ B, ∀ b, G.vertex e b ∈ X)
    {t : Fin 3 → V} (P : G.K23LayoutOn B t) : G.K23On B X := by
  classical
  let f (i : Bool) (j : Fin 3) := Classical.choose (P.unique i j)
  have hf (i : Bool) (j : Fin 3) := (Classical.choose_spec (P.unique i j)).1
  have hBox (i : Bool) (j : Fin 3) :
      BoxLink i j (P.box (G.vertex (f i j) false)) (P.box (G.vertex (f i j) true)) := (hf i j).2
  let b (i : Bool) (j : Fin 3) := if P.box (G.vertex (f i j) false) = .inl i then false else true
  refine ⟨P.box,f,b,fun i j => (hf i j).1,?_,?_,?_,hEnds⟩
  · intro i j
    rcases hBox i j with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> simp [b,h₀,h₁]
  · intro i j
    rcases hBox i j with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> simp [b,h₀,h₁]
  · intro e he hn
    obtain ⟨i,j,h⟩ := P.noOther e he hn
    exact ⟨i,j,(Classical.choose_spec (P.unique i j)).2 e ⟨he,h⟩⟩

theorem ofLayout_marks (hEnds : ∀ e ∈ B, ∀ b, G.vertex e b ∈ X)
    {t : Fin 3 → V} (P : G.K23LayoutOn B t) (ht : ∀ j, t j ∈ X) (j : Fin 3) :
    t j ∈ (ofLayout hEnds P).shore (.inr j) :=
  (ofLayout hEnds P).mem_shore.mpr ⟨ht j,P.terminal j⟩

end K23On

private theorem exists_cubic_active_of_theta {A : Finset E} (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (h : G.UnbalancedThetaOn A) :
    ∃ v ∈ G.wateringVertices A, G.subgraphDegree A v = 3 := by
  obtain ⟨C,Y,hC,hCir,_,a,b,p,ha,_,hne,_,_,hp,_⟩ := h
  obtain ⟨f,hf,j,hEq⟩ := p.exists_incidence_of_mem_vertices_of_ne_nil
    (p.edges_ne_nil_of_endpoints_ne hne) p.start_mem_vertices
  have hD : G.subgraphDegree C a ≤ G.subgraphDegree A a := G.subgraphDegree_mono hC a
  have hDA : G.subgraphDegree A a ≠ 2 := by
    intro he
    have hdc : G.subgraphDegree C a = G.subgraphDegree A a := (hCir.degree a ha).trans he.symm
    exact (hp f hf).2
      (G.endpoint_mem_of_same_subgraphDegree hC (hp f hf).1 j (hEq.symm ▸ hdc))
  rw [hCir.degree a ha] at hD
  refine ⟨a,G.mem_wateringVertices.mpr (hEq ▸ G.supportDegree_pos_of_end (hp f hf).1 j),?_⟩
  have := hMax a
  omega

namespace MinimalBadWatering

variable {G}

theorem not_single_negative_of_degreeTwoK23
    (hK23 : DegreeTwoK23Theorem.{u})
    {A : Finset E} (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {e : E} (he : e ∈ A) (hne : G.negative e)
    (hPos : ∀ f ∈ A, f ≠ e → ¬ G.negative f) : False := by
  classical
  let W := G.wateringVertices A
  let F := G.seriesClass A e
  let B := A \ F
  have hLoop : ∀ f ∈ A, G.vertex f false ≠ G.vertex f true := fun f hf => bad.loopless hf
  have hTheta := bad.hasTheta_of_some_of_no_negativeLoop (by
    rintro ⟨f,hf,hL,_⟩
    exact hLoop f hf hL)
  obtain ⟨v,hv,hD⟩ := G.exists_cubic_active_of_theta bad.shrubbery.subcubic hTheta
  have hAW : ∀ f ∈ A, ∀ b, G.vertex f b ∈ W :=
    fun f hf b => G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end hf b)
  have h₃ : G.NoCubicInBalancedTwoShore A W :=
    fun X hX _ hCut hB hO hC v hv => bad.balanced_twoCut_degree_two hX hCut hB (Or.inr ⟨hO,hC⟩) hv
  obtain ⟨X,_,hCore⟩ := G.exists_singleNegativeCore he hAW bad.connected_active
    bad.bridgelessOn hLoop hPos h₃ hv hD
  obtain ⟨x₀,hx₀,x₁,hx₁,hx,hPorts,hTerm,y₀,hy₀,y₁,hy₁,hy,hy₀D,hy₁D⟩ :=
    hCore.two_distinct_ports G bad.shrubbery
  have hNe (y : V) (hD : G.subgraphDegree A y = 2) : y ≠ x₀ ∧ y ≠ x₁ := by
    constructor
    · intro heq
      rw [heq,(hTerm _ (Or.inl rfl)).2] at hD
      omega
    · intro heq
      rw [heq,(hTerm _ (Or.inr rfl)).2] at hD
      omega
  have hSize : 3 ≤ X.card := by
    have hsub : ({x₀,x₁,y₀} : Finset V) ⊆ X := by
      intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hx₀
      · exact hx₁
      · exact hy₀
    have hCount := Finset.card_le_card hsub
    have hn := hNe y₀ hy₀D
    simpa [Finset.card_insert_of_notMem,hx,hn.1.symm,hn.2.symm] using hCount
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hMax (v : V) : G.subgraphDegree B v ≤ 3 :=
    (G.subgraphDegree_mono hBA v).trans (bad.shrubbery.subcubic v)
  have hTwo := G.twoConnected_of_bridgelessOn hCore.inside hCore.connected hSize hMax hCore.bridgeless
  have hEnds (f : E) (hf : f ∈ B) (b : Bool) : G.vertex f b ∈ X := by
    have h := (G.mem_edgesInside.mp (hCore.inside hf)).2
    cases b
    · exact h.1
    · exact h.2
  let t (j : Fin 3) : V := if j = 0 then x₁ else if j = 1 then y₀ else y₁
  have hTM (j : Fin 3) : t j ∈ X := by
    fin_cases j <;> first | exact hx₁ | exact hy₀ | exact hy₁
  have ht : Function.Injective t := by
    intro i j heq
    have hy₀ne := (hNe y₀ hy₀D).2
    have hy₁ne := (hNe y₁ hy₁D).2
    fin_cases i <;> fin_cases j <;> simp [t,hy₀ne,hy₀ne.symm,hy₁ne,hy₁ne.symm,hy,hy.symm] at heq ⊢
  have hCut (S : Finset V) (hS : S ⊂ X) (hn : S.Nonempty) : 2 ≤ (G.boundaryOn B S).card := by
    have hp := G.boundaryOn_card_pos_of_connectedOn B hCore.connected hn hS
    have hOne := G.boundaryOn_card_ne_one_of_bridgeless hCore.bridgeless S
    change (G.boundaryOn B S).card ≠ 1 at hOne
    omega
  have hDegDebt (y : V) (hyX : y ∈ X) (hyD : G.subgraphDegree A y = 2) :
      G.subgraphDegree B y = 2 := by
    have hfA : F ⊆ A := fun f hf => (G.mem_seriesClass.mp hf).1
    have hU : B ∪ F = A := Finset.sdiff_union_of_subset hfA
    have hDis : Disjoint B F := Finset.disjoint_left.mpr
      (fun f hf hf' => (Finset.mem_sdiff.mp hf).2 hf')
    have hF : G.subgraphDegree F y = 0 := by
      have hEq := hPorts y hyX
      rw [if_neg (fun h => h.elim (hNe y hyD).1 (hNe y hyD).2)] at hEq
      exact hEq
    rw [← hU,G.subgraphDegree_union hDis,hF,add_zero] at hyD
    exact hyD
  have htD (j : Fin 3) : G.subgraphDegree B (t j) = 2 := by
    fin_cases j
    · exact (hTerm _ (Or.inr rfl)).1
    · exact hDegDebt y₀ hy₀ hy₀D
    · exact hDegDebt y₁ hy₁ hy₁D
  have hNo : ¬ ∃ C ⊆ B, ∃ Y, G.CircuitOn C Y ∧ ∀ j, t j ∈ Y := by
    rintro ⟨C,hC,Y,hCyc,hY⟩
    have hxF : G.subgraphDegree F x₁ = 1 := by
      have hh := hPorts x₁ hx₁
      rw [if_pos (Or.inr rfl)] at hh
      exact hh
    exact bad.no_core_circuit_through_port_and_two_degreeTwo G hCore hPos hC hCyc
      (hY 0) hxF (hY 1) (hY 2) hy hy₀D hy₁D
  obtain ⟨P⟩ := hK23 _ _ G B X hEnds hCut (fun f hf => hLoop f (hBA hf)) hMax t ht htD hNo
  let H := K23On.ofLayout hEnds P
  let M : G.SingleNegativeChart A e W X :=
    { core := hCore
      board := H
      bad := bad
      bridges := bad.bridgelessOn
      loopless := hLoop
      negative_mem := he
      negative := hne
      positive_other := hPos
      two_connected := hTwo
      first := x₀
      first_mem := hx₀
      mark := t
      marks_mem := K23On.ofLayout_marks hEnds P hTM
      first_ne := hx
      ports := hPorts
      second_degree := (hTerm _ (Or.inr rfl)).1
      degree_two := by intro j hj; fin_cases j <;> first | exact (hj rfl).elim | exact hy₀D | exact hy₁D
      no_cubic_with_theta_outside := fun Z hZ _ hcut hBal hTh v hv =>
        bad.balanced_twoCut_degree_two hZ hcut hBal (Or.inl hTh) hv }
  exact M.impossible

/-- The negative support of a bad shrubbery has size at least two.
This applies to any switch, including a signature of minimum size. -/
theorem negCount_ge_two_of_degreeTwoK23
    (hK23 : DegreeTwoK23Theorem.{u})
    {A : Finset E} (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0)) :
    2 ≤ G.negCount A := by
  classical
  by_contra hn
  let N := A.filter G.negative
  change ¬ (2 ≤ N.card) at hn
  have hNN : N.Nonempty := by
    by_contra hN
    have hN' := Finset.not_nonempty_iff_eq_empty.mp hN
    have hPos : ∀ f ∈ A, ¬ G.negative f := by
      intro f hf hneg
      have h : f ∈ N := Finset.mem_filter.mpr ⟨hf,hneg⟩
      rw [hN'] at h
      exact Finset.notMem_empty _ h
    obtain ⟨C,Y,hC,_,hUn,_⟩ := bad.hasTheta_of_some_of_no_negativeLoop (by
      rintro ⟨e,he,hL,_⟩
      exact bad.loopless he hL)
    exact hUn (G.balancedOn_of_all_positive (fun f hf => hPos f (hC hf)))
  have hNcard : N.card = 1 := by
    have h := Finset.card_pos.mpr hNN
    omega
  obtain ⟨e,hN⟩ := Finset.card_eq_one.mp hNcard
  have he : e ∈ N := by rw [hN]; simp
  have ⟨heA,heNeg⟩ := Finset.mem_filter.mp he
  have hPos (f : E) (hf : f ∈ A) (hfne : f ≠ e) : ¬ G.negative f := by
    intro hNeg
    have h : f ∈ N := Finset.mem_filter.mpr ⟨hf,hNeg⟩
    rw [hN,Finset.mem_singleton] at h
    exact hfne h
  exact bad.not_single_negative_of_degreeTwoK23 hK23 heA heNeg hPos

end MinimalBadWatering

end Flow8.SignedGraph
