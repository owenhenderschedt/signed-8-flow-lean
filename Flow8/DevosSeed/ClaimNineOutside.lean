import Flow8.DevosSeed.ClaimNineLift

/-! The complement of a lifted circuit cannot carry a projected circuit
through a fibre it visits. This is the degree-three incidence argument
used to certify balance of the outside in Claims 9 and 10. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F L : Finset E}

noncomputable def projectSupport (F P : Finset E) : Finset ↥F := by
  classical
  exact Finset.univ.filter (fun f => f.val ∈ P)

@[simp] theorem mem_projectSupport {F P : Finset E} {f : ↥F} :
    f ∈ projectSupport F P ↔ f.val ∈ P := by
  classical
  simp [projectSupport]

/-- Boundary parity on an original fibre is exactly the degree parity
of the projected edge selection at that quotient vertex. -/
theorem degree_projectSupport_eq_boundary (hA : B ∪ F = A)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    {P : Finset E} (hPA : P ⊆ A) (k : G.supportComponent B) :
    (G.supportQuotient B F).subgraphDegree (projectSupport F P) k =
      (G.boundaryOn P (G.supportFibre B k)).card := by
  classical
  let Q := G.supportQuotient B F
  have hc (e : E) : e ∈ G.boundaryOn P (G.supportFibre B k) ↔ e ∈ P ∧ e ∈ F ∧
      (G.supportComponentOf B (G.vertex e false) = k ∨ G.supportComponentOf B (G.vertex e true) = k) := by
    have h (e : E) : e ∈ G.boundaryOn P (G.supportFibre B k) ↔
        e ∈ P ∧ e ∈ G.boundaryOn A (G.supportFibre B k) := by
      simp only [G.mem_boundaryOn]
      exact ⟨fun h => ⟨h.1,hPA h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [h,G.boundary_eq_filter_of_fibres hA hF k,Finset.mem_filter]
  unfold subgraphDegree
  rw [Finset.product_eq_sprod]
  apply Finset.card_bij (fun (a : Incidence (↥F)) _ => a.1.val)
  · rintro ⟨f,b⟩ hf
    have hs := Finset.mem_filter.mp hf
    refine (hc f.val).mpr ⟨mem_projectSupport.mp (Finset.mem_product.mp hs.1).1,f.property,?_⟩
    cases b
    · exact Or.inl hs.2
    · exact Or.inr hs.2
  · rintro ⟨f,b⟩ hf ⟨g,c⟩ hg h
    have hh : f = g := Subtype.ext h
    subst g
    have h₀ : Q.vertex f b = k := (Finset.mem_filter.mp hf).2
    have h₁ : Q.vertex f c = k := (Finset.mem_filter.mp hg).2
    have hbc : b = c := by
      cases b <;> cases c <;> try rfl
      · exact (hF f.val f.property (h₀.trans h₁.symm)).elim
      · exact (hF f.val f.property (h₁.trans h₀.symm)).elim
    exact Prod.ext rfl hbc
  · intro e he
    obtain ⟨heP,heF,h⟩ := (hc e).mp he
    let f : ↥F := ⟨e,heF⟩
    have hi (b : Bool) : (f,b) ∈ (projectSupport F P) ×ˢ (Finset.univ : Finset Bool) :=
      Finset.mem_product.mpr ⟨mem_projectSupport.mpr heP,Finset.mem_univ _⟩
    rcases h with h | h
    · exact ⟨(f,false),Finset.mem_filter.mpr ⟨hi false,h⟩,rfl⟩
    · exact ⟨(f,true),Finset.mem_filter.mpr ⟨hi true,h⟩,rfl⟩

/-- The selected quotient circuits may be constructed on their own
retained edge types. Their degree count agrees in the larger quotient. -/
lemma degree_project_self {L F : Finset E} (hLF : L ⊆ F) (k : G.supportComponent B) :
    (G.supportQuotient B F).subgraphDegree (projectSupport F L) k =
      (G.supportQuotient B L).subgraphDegree Finset.univ k := by
  classical
  unfold subgraphDegree
  rw [Finset.product_eq_sprod,Finset.product_eq_sprod,Finset.univ_product_univ]
  symm
  apply Finset.card_bij (fun (a : Incidence ↥L) _ => (⟨a.1.val,hLF a.1.property⟩,a.2))
  · rintro ⟨f,b⟩ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_projectSupport.mpr f.property,Finset.mem_univ _⟩,
      (Finset.mem_filter.mp h).2⟩
  · rintro ⟨f,b⟩ _ ⟨g,c⟩ _ h
    exact Prod.ext (Subtype.ext (congrArg (fun a : Incidence ↥F => a.1.val) h))
      (congrArg (fun a : Incidence ↥F => a.2) h)
  · rintro ⟨f,b⟩ h
    obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp h
    have hf : f.val ∈ L := mem_projectSupport.mp (Finset.mem_product.mp h₀).1
    let g : ↥L := ⟨f.val,hf⟩
    exact ⟨(g,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩,Prod.ext (Subtype.ext rfl) rfl⟩

/-- Every negative edge has a series-equivalent edge incident with a
visited fibre. Any circuit disjoint from the lifted route misses those
incidences and therefore contains no negative edges. -/
theorem balanced_outside_of_negative_paths_meet_routes {X : Finset (G.supportComponent B)}
    (R : ∀ k : ↥X, G.QuotientRoute B L k) (hC : (G.supportQuotient B L).CircuitOn Finset.univ X)
    (hA : B ∪ F = A) (hBF : Disjoint B F) (hLF : L ⊆ F)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (hBPos : ∀ e ∈ B, ¬ G.negative e)
    (hMax : ∀ k, (G.supportQuotient B F).subgraphDegree Finset.univ k ≤ 3)
    (hHit : ∀ f : ↥F, G.negative f.val → ∃ (e : ↥F) (b : Bool),
      (G.supportQuotient B F).SameCycleCoordinate Finset.univ f e ∧
        (G.supportQuotient B F).vertex e b ∈ X) :
    G.BalancedOn (G.outsideSupport A (G.routeCarrier R)) := by
  classical
  let Q := G.supportQuotient B F
  let Y := G.routeCarrier R
  have hLift := G.circuitOn_of_routes R hC (hBF.mono_right hLF)
  by_contra hn
  obtain ⟨P,U,hP,hPC,hUn⟩ := G.exists_unbalanced_circuitOn (G.outsideSupport A Y) hn
  have hPA : P ⊆ A := hP.trans (Finset.filter_subset _ _)
  let D := projectSupport F P
  let L' := projectSupport F L
  have even : Q.EvenOn D := fun k => by
    rw [G.degree_projectSupport_eq_boundary hA hF hPA k]
    exact G.even_boundaryOn_of_even_support P (G.supportFibre B k) (hPC.even_degrees G)
  have dis : Disjoint D L' := by
    apply Finset.disjoint_left.mpr
    intro f h₁ h₂
    have hmem : f.val ∈ G.routeEdges R ∪ L := Finset.mem_union.mpr (Or.inr (mem_projectSupport.mp h₂))
    exact ((Finset.mem_filter.mp (hP (mem_projectSupport.mp h₁))).2.1)
      (G.mem_edgesInside.mp (hLift.inside hmem)).2.1
  have zero (k : G.supportComponent B) (hk : k ∈ X) : Q.subgraphDegree D k = 0 := by
    have hd : Q.subgraphDegree L' k = 2 := (G.degree_project_self hLF k).trans (hC.degree k hk)
    have hh := Q.subgraphDegree_mono (Finset.subset_univ (D ∪ L')) k
    rw [Q.subgraphDegree_union dis,hd] at hh
    have hm : Q.subgraphDegree Finset.univ k ≤ 3 := hMax k
    have he := even k
    rw [Nat.even_iff] at he
    omega
  apply hUn
  apply G.balancedOn_of_all_positive
  intro e he hen
  have hf : e ∈ F := (Finset.mem_union.mp (hA.symm ▸ hPA he)).resolve_left (fun hb => hBPos e hb hen)
  obtain ⟨f,b,hfE,hfX⟩ := hHit ⟨e,hf⟩ hen
  have hfD : f ∈ D := (hfE D (Finset.subset_univ _) even).mp (mem_projectSupport.mpr he)
  have hfPos := Q.subgraphDegree_pos_of_endpoint hfD b
  rw [zero _ hfX] at hfPos
  exact (Nat.lt_irrefl _ hfPos).elim

end Flow8.SignedGraph
