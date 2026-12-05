import Flow8.DevosSeed.TwoConnected
import Flow8.DevosSeed.StructureCircuits

/-! The series-edge class in Claim 6 of Lemma 6.13. On a bridgeless
support, two distinct edges form a two-edge cut exactly when their
coordinates agree in every even edge selection. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

def EvenOn (A : Finset E) : Prop := ∀ v, Even (G.subgraphDegree A v)

def SameCycleCoordinate (A : Finset E) (e f : E) : Prop :=
  ∀ C ⊆ A, G.EvenOn C → (e ∈ C ↔ f ∈ C)

lemma sameCycleCoordinate_refl (A : Finset E) (e : E) : G.SameCycleCoordinate A e e :=
  fun _ _ _ => Iff.rfl

lemma sameCycleCoordinate_symm {A : Finset E} {e f : E} (h : G.SameCycleCoordinate A e f) :
    G.SameCycleCoordinate A f e := fun C hC hE => (h C hC hE).symm

lemma sameCycleCoordinate_trans {A : Finset E} {e f g : E}
    (h₀ : G.SameCycleCoordinate A e f) (h₁ : G.SameCycleCoordinate A f g) :
    G.SameCycleCoordinate A e g := fun C hC hE => (h₀ C hC hE).trans (h₁ C hC hE)

lemma boundaryOn_mono {B A : Finset E} (hBA : B ⊆ A) (W : Finset V) :
    G.boundaryOn B W ⊆ G.boundaryOn A W := fun e he =>
  let h := G.mem_boundaryOn.mp he
  G.mem_boundaryOn.mpr ⟨hBA h.1,h.2⟩

lemma reachable_step_of_mem (A : Finset E) (e : E) (he : e ∈ A) (b : Bool) :
    (G.underlyingOn (↑A : Set E)).Reachable (G.vertex e b) (G.vertex e (!b)) := by
  by_cases hf : G.vertex e b = G.vertex e (!b)
  · rw [hf]
  · exact (show (G.underlyingOn (↑A : Set E)).Adj _ _ from ⟨hf,e,he,b,rfl,rfl⟩).reachable

noncomputable def reachableShore (A : Finset E) (r : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => (G.underlyingOn (↑A : Set E)).Reachable r v

@[simp] theorem mem_reachableShore {A : Finset E} {r v : V} :
    v ∈ G.reachableShore A r ↔ (G.underlyingOn (↑A : Set E)).Reachable r v := by
  classical
  simp [reachableShore]

/-- The reachable shore has no boundary in the support used to reach it. -/
lemma boundaryOn_reachable_eq_empty (A : Finset E) (r : V) :
    G.boundaryOn A (G.reachableShore A r) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨ha,hc⟩ := G.mem_boundaryOn.mp he
  apply hc
  apply propext
  simp only [G.mem_reachableShore]
  constructor
  · intro h
    exact h.trans (G.reachable_step_of_mem A e ha false)
  · intro h
    exact h.trans (G.reachable_step_of_mem A e ha true)

/-- A concrete edge of an even support is not a bridge. -/
theorem bridgelessOn_of_evenOn {A : Finset E} (hA : G.EvenOn A) : G.BridgelessOn A := by
  classical
  intro e he
  by_contra hMiss
  let B := A.erase e
  let W := G.reachableShore B (G.vertex e false)
  have hf : G.vertex e false ∈ W := by simp [W]
  have ht : G.vertex e true ∉ W := by
    intro h
    exact hMiss (G.mem_reachableShore.mp h)
  have hb : e ∈ G.boundaryOn A W := G.mem_boundaryOn.mpr ⟨he,fun h => ht (h ▸ hf)⟩
  have hb' : G.boundaryOn B W = ∅ := G.boundaryOn_reachable_eq_empty B _
  have hs : G.boundaryOn A W = {e} := by
    ext d
    constructor
    · intro hd
      by_contra h
      obtain ⟨hA,hCut⟩ := G.mem_boundaryOn.mp hd
      have hne : d ≠ e := by simpa using h
      have hB : d ∈ G.boundaryOn B W := G.mem_boundaryOn.mpr ⟨Finset.mem_erase.mpr ⟨hne,hA⟩,hCut⟩
      rw [hb'] at hB
      exact Finset.notMem_empty _ hB
    · intro h
      rcases Finset.mem_singleton.mp h with rfl
      exact hb
  have hEven := G.even_boundaryOn_of_even_support A W hA
  rw [hs, Finset.card_singleton] at hEven
  exact (by decide : ¬Even (1 : ℕ)) hEven

/-- An edge and any alternate path give an even selection containing that
edge and avoiding every other omitted edge. -/
theorem exists_evenOn_of_alternate {A B : Finset E} {e : E} (he : e ∈ A) (hB : B ⊆ A)
    (hen : e ∉ B) (hr : (G.underlyingOn (↑B : Set E)).Reachable (G.vertex e false) (G.vertex e true)) :
    ∃ C ⊆ A, G.EvenOn C ∧ e ∈ C ∧ C ⊆ insert e B := by
  classical
  obtain ⟨p,hPV,hPE,hP⟩ := G.exists_actual_path_of_reachable B hr
  let C := insert e p.edges.toFinset
  have he' : e ∉ p.edges := fun h => hen (hP e h)
  have hd : Disjoint ({e} : Finset E) p.edges.toFinset := by simpa using he'
  have hm : C ⊆ insert e B := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (hP f (List.mem_toFinset.mp hf'))
  refine ⟨C, hm.trans (Finset.insert_subset he hB), ?_, Finset.mem_insert_self .., hm⟩
  intro v
  rw [show C = {e} ∪ p.edges.toFinset by simp [C, Finset.singleton_union],
    G.subgraphDegree_union hd,G.single_subgraphDegree,Nat.even_iff]
  have h := G.actual_path_degree p hPV hPE v
  omega

lemma exists_evenOn_containing {A : Finset E} (hBr : G.BridgelessOn A) {e : E} (he : e ∈ A) :
    ∃ C ⊆ A, G.EvenOn C ∧ e ∈ C := by
  obtain ⟨C,hC,hE,heC,_⟩ := G.exists_evenOn_of_alternate he (Finset.erase_subset e A)
    (Finset.notMem_erase e A) (hBr e he)
  exact ⟨C,hC,hE,heC⟩

/-- A two-edge cut imposes equal membership for every even support. -/
theorem sameCycleCoordinate_of_two_cut {A : Finset E} {e f : E} (h : e ≠ f)
    (W : Finset V) (hCut : G.boundaryOn A W = {e,f}) : G.SameCycleCoordinate A e f := by
  classical
  intro B hBA hEven
  have hBcut : G.boundaryOn B W = B ∩ {e,f} := by
    rw [← hCut]
    ext t
    simp only [G.mem_boundaryOn, Finset.mem_inter]
    constructor
    · intro h
      exact ⟨h.1,hBA h.1,h.2⟩
    · rintro ⟨hB,_,ht⟩
      exact ⟨hB,ht⟩
  have he := G.even_boundaryOn_of_even_support B W hEven
  rw [hBcut] at he
  by_cases hE : e ∈ B <;> by_cases hF : f ∈ B <;> simp [hE,hF]
  · have hp : B ∩ {e,f} = {e} := by ext g; simp [hE,hF, h, and_or_left, eq_comm]
    rw [hp, Finset.card_singleton] at he
    exact (by decide : ¬Even (1 : ℕ)) he
  · have hp : B ∩ {e,f} = {f} := by ext g; simp [hE,hF, h, and_or_left, eq_comm]
    rw [hp, Finset.card_singleton] at he
    exact (by decide : ¬Even (1 : ℕ)) he

/-- Conversely, equal coordinates imply a two-edge cut in a bridgeless
support. Both edges are concrete edge IDs. -/
theorem exists_two_cut_of_sameCycleCoordinate {A : Finset E} {e f : E}
    (hBr : G.BridgelessOn A) (he : e ∈ A) (hEF : e ≠ f)
    (hC : G.SameCycleCoordinate A e f) : ∃ W, G.boundaryOn A W = {e,f} := by
  classical
  let B := (A.erase e).erase f
  have hMiss : ¬ (G.underlyingOn (↑B : Set E)).Reachable (G.vertex e false) (G.vertex e true) := by
    intro h
    have hB : B ⊆ A := (Finset.erase_subset f _).trans (Finset.erase_subset e _)
    have hne : e ∉ B := by simp [B]
    obtain ⟨C,hCA,hCE,hCE',hCB⟩ := G.exists_evenOn_of_alternate he hB hne h
    have hf := (hC C hCA hCE).mp hCE'
    have hF' := hCB hf
    simp [B,hEF.symm] at hF'
  let W := G.reachableShore B (G.vertex e false)
  have hL : G.vertex e false ∈ W := by simp [W]
  have hR : G.vertex e true ∉ W := by simpa [W] using hMiss
  have hb : e ∈ G.boundaryOn A W := G.mem_boundaryOn.mpr ⟨he,fun h => hR (h ▸ hL)⟩
  have hb' : G.boundaryOn B W = ∅ := G.boundaryOn_reachable_eq_empty B _
  have hsub : G.boundaryOn A W ⊆ {e,f} := by
    intro d hd
    by_contra hNo
    obtain ⟨hdA,hdC⟩ := G.mem_boundaryOn.mp hd
    obtain ⟨h₁,h₂⟩ : d ≠ e ∧ d ≠ f := by simpa using hNo
    have hdB : d ∈ B := Finset.mem_erase.mpr ⟨h₂,Finset.mem_erase.mpr ⟨h₁,hdA⟩⟩
    have hEmpty : d ∈ G.boundaryOn B W := G.mem_boundaryOn.mpr ⟨hdB,hdC⟩
    rw [hb'] at hEmpty
    exact Finset.notMem_empty _ hEmpty
  have hm : G.underlyingOn (↑(A.erase e) : Set E) ≤ G.underlyingOn (↑A : Set E) := by
    rintro u v ⟨hne,f,hf,b,h0,h1⟩
    exact ⟨hne,f,(Finset.mem_erase.mp hf).2,b,h0,h1⟩
  have hGe' : 2 ≤ (G.boundaryOn A W).card :=
    G.boundaryOn_card_ge_two_of_reachable hBr ((hBr e he).mono' hm).symm hR hL
  refine ⟨W, Finset.eq_of_subset_of_card_le hsub ?_⟩
  simpa [Finset.card_insert_of_notMem,hEF] using hGe'


noncomputable def seriesClass (A : Finset E) (e : E) : Finset E := by
  classical
  exact A.filter (G.SameCycleCoordinate A e)

@[simp] theorem mem_seriesClass {A : Finset E} {e f : E} :
    f ∈ G.seriesClass A e ↔ f ∈ A ∧ G.SameCycleCoordinate A e f := by
  classical
  simp [seriesClass]

/-- The cut-based definition in Claim 6 agrees with the cycle-coordinate
class. The `e = f` case includes the distinguished edge itself. -/
theorem mem_seriesClass_iff_two_cut {A : Finset E} {e f : E}
    (hBr : G.BridgelessOn A) (he : e ∈ A) :
    f ∈ G.seriesClass A e ↔ e = f ∨ ∃ W, G.boundaryOn A W = {e,f} := by
  classical
  by_cases hef : e = f
  · subst f
    exact iff_of_true (G.mem_seriesClass.mpr ⟨he,G.sameCycleCoordinate_refl A e⟩) (Or.inl rfl)
  · constructor
    · intro hf
      exact Or.inr (G.exists_two_cut_of_sameCycleCoordinate hBr he hef (G.mem_seriesClass.mp hf).2)
    · rintro (h | ⟨W,hW⟩)
      · exact (hef h).elim
      · have hf : f ∈ G.boundaryOn A W := by rw [hW]; simp
        exact G.mem_seriesClass.mpr ⟨(G.mem_boundaryOn.mp hf).1,
          G.sameCycleCoordinate_of_two_cut hef W hW⟩

lemma underlyingOn_mono_finite {A B : Finset E} (h : A ⊆ B) :
    G.underlyingOn (↑A : Set E) ≤ G.underlyingOn (↑B : Set E) := by
  rintro u v ⟨hne,e,he,b,h₀,h₁⟩
  exact ⟨hne,e,h he,b,h₀,h₁⟩

/-- Even edge supports are closed under symmetric difference. -/
theorem evenOn_symmetricDifference {A B : Finset E} (ha : G.EvenOn A) (hb : G.EvenOn B) :
    G.EvenOn ((A \ B) ∪ (B \ A)) := by
  intro v
  have h₁ : G.subgraphDegree (A \ B) v + G.subgraphDegree (A ∩ B) v = G.subgraphDegree A v := by
    rw [← G.subgraphDegree_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have h₂ : G.subgraphDegree (B \ A) v + G.subgraphDegree (A ∩ B) v = G.subgraphDegree B v := by
    rw [Finset.inter_comm A B, ← G.subgraphDegree_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hd : Disjoint (A \ B) (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1
  rw [G.subgraphDegree_union hd,Nat.even_iff]
  have hA := Nat.even_iff.mp (ha v)
  have hB := Nat.even_iff.mp (hb v)
  omega

/-- Removing a whole series class leaves no bridge in the retained edge
support. If a retained edge required the class in every cycle, taking a
symmetric difference would force it to have the same cycle coordinate. -/
theorem bridgelessOn_sdiff_seriesClass {A : Finset E} (hBr : G.BridgelessOn A)
    (e : E) : G.BridgelessOn (A \ G.seriesClass A e) := by
  classical
  let F := G.seriesClass A e
  let A' := A \ F
  intro f hf
  have hfA := (Finset.mem_sdiff.mp hf).1
  have hfF := (Finset.mem_sdiff.mp hf).2
  by_contra hmiss
  have implies (C : Finset E) (hCA : C ⊆ A) (hEven : G.EvenOn C) (hfC : f ∈ C) : e ∈ C := by
    by_contra heNo
    have hSub : C ⊆ A' := by
      intro g hg
      refine Finset.mem_sdiff.mpr ⟨hCA hg,?_⟩
      intro hgF
      exact heNo (((G.mem_seriesClass.mp hgF).2 C hCA hEven).mpr hg)
    have hR := G.bridgelessOn_of_evenOn hEven f hfC
    exact hmiss (hR.mono' (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ hSub)))
  obtain ⟨D,hDA,hEvenD,hfD⟩ := G.exists_evenOn_containing hBr hfA
  have heD := implies D hDA hEvenD hfD
  apply hfF
  refine G.mem_seriesClass.mpr ⟨hfA,?_⟩
  intro C hCA hEven
  constructor
  · intro heC
    by_contra hfNo
    let S := (D \ C) ∪ (C \ D)
    have hSA : S ⊆ A := by
      intro g hg
      rcases Finset.mem_union.mp hg with hg | hg
      · exact hDA (Finset.mem_sdiff.mp hg).1
      · exact hCA (Finset.mem_sdiff.mp hg).1
    have hEvenS : G.EvenOn S := G.evenOn_symmetricDifference hEvenD hEven
    have hfS : f ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hfD,hfNo⟩))
    have heS := implies S hSA hEvenS hfS
    simp [S,heC,heD] at heS
  · exact implies C hCA hEven

end Flow8.SignedGraph
