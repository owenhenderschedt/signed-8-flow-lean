import Flow8.DevosSeed.BalancedShoreCounts

/-! Boundary accounting for the terminal-path hull. If each component of
the omitted part has only one attachment edge, its unique attachment
uses up one distinct outer edge of the original shore. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

def CrossIncidence (A : Finset E) (X : Finset V) (e : E) (b : Bool) : Prop :=
  e ∈ A ∧ G.vertex e b ∈ X ∧ G.vertex e (!b) ∉ X

theorem CrossIncidence.mem_boundaryOn {A : Finset E} {X : Finset V} {e : E} {b : Bool}
    (h : G.CrossIncidence A X e b) : e ∈ G.boundaryOn A X := by
  refine G.mem_boundaryOn.mpr ⟨h.1, fun he => h.2.2 ?_⟩
  cases b
  · exact he ▸ h.2.1
  · exact he.symm ▸ h.2.1

theorem exists_crossIncidence {A : Finset E} {X : Finset V} {e : E}
    (h : e ∈ G.boundaryOn A X) : ∃ b, G.CrossIncidence A X e b := by
  obtain ⟨hA,hX⟩ := G.mem_boundaryOn.mp h
  by_cases h₀ : G.vertex e false ∈ X
  · refine ⟨false,hA,h₀,?_⟩
    intro h₁
    exact hX (propext ⟨fun _ => h₁, fun _ => h₀⟩)
  · refine ⟨true,hA,?_,h₀⟩
    by_contra h₁
    exact hX (propext ⟨fun h => (h₀ h).elim, fun h => (h₁ h).elim⟩)

theorem CrossIncidence.bit_unique {A : Finset E} {X : Finset V} {e : E} {b c : Bool}
    (h : G.CrossIncidence A X e b) (h' : G.CrossIncidence A X e c) : b = c := by
  unfold CrossIncidence at h h'
  cases b <;> cases c <;> simp_all

abbrev branchGraph (A : Finset E) (D : Finset V) : SimpleGraph (LeftShore D) :=
  (G.underlyingOn (↑A : Set E)).induce (↑D : Set V)

def BranchLink (A : Finset E) (D : Finset V) (u v : V) : Prop :=
  ∃ (hu : u ∈ D) (hv : v ∈ D), (G.branchGraph A D).Reachable ⟨u,hu⟩ ⟨v,hv⟩

theorem BranchLink.symm {A : Finset E} {D : Finset V} {u v : V}
    (h : G.BranchLink A D u v) : G.BranchLink A D v u := by
  obtain ⟨hu,hv,hr⟩ := h
  exact ⟨hv,hu,hr.symm⟩

theorem BranchLink.trans {A : Finset E} {D : Finset V} {u v w : V}
    (h : G.BranchLink A D u v) (k : G.BranchLink A D v w) : G.BranchLink A D u w := by
  obtain ⟨hu,hv,hr⟩ := h
  obtain ⟨hv',hw,hs⟩ := k
  exact ⟨hu,hw,hr.trans hs⟩

theorem branchLink_edge {A : Finset E} {D : Finset V} {e : E} (he : e ∈ A)
    (b : Bool) (h₀ : G.vertex e b ∈ D) (h₁ : G.vertex e (!b) ∈ D) :
    G.BranchLink A D (G.vertex e b) (G.vertex e (!b)) := by
  refine ⟨h₀,h₁,?_⟩
  by_cases h : G.vertex e b = G.vertex e (!b)
  · have hEq : (⟨G.vertex e b,h₀⟩ : LeftShore D) = ⟨G.vertex e (!b),h₁⟩ :=
      Subtype.ext h
    rw [hEq]
  · exact (show (G.branchGraph A D).Adj ⟨_,h₀⟩ ⟨_,h₁⟩ from
      ⟨h,e,he,b,rfl,rfl⟩).reachable

/-- Any non-exterior boundary edge of the hull can be assigned an
outer boundary edge reached along its branch, or is already exterior. -/
private theorem find_branch_exit {A : Finset E} {X Y : Finset V}
    (hYX : Y ⊆ X) (hBr : G.BridgelessOn A)
    (hAtt : ∀ e f b c, G.CrossIncidence A Y e b → G.CrossIncidence A Y f c →
      G.BranchLink A (X \ Y) (G.vertex e (!b)) (G.vertex f (!c)) → e = f)
    {e : E} {b : Bool} (he : G.CrossIncidence A Y e b) :
    ∃ (f : E) (c : Bool), G.CrossIncidence A X f c ∧
      ((f = e ∧ G.vertex f c ∈ Y) ∨ G.BranchLink A (X \ Y) (G.vertex e (!b)) (G.vertex f c)) := by
  classical
  by_cases hX : G.vertex e (!b) ∈ X
  · let D := X \ Y
    let d := G.vertex e (!b)
    have hd : d ∈ D := Finset.mem_sdiff.mpr ⟨hX,he.2.2⟩
    let U := D.filter (fun v => G.BranchLink A D d v)
    have hU (u : V) : u ∈ U ↔ G.BranchLink A D d u := by
      constructor
      · intro hu
        exact (Finset.mem_filter.mp hu).2
      · intro hu
        exact Finset.mem_filter.mpr ⟨hu.2.choose,hu⟩
    have hud : d ∈ U := (hU d).mpr ⟨hd,hd,.refl _⟩
    have hUsub : U ⊆ D := Finset.filter_subset _ _
    by_contra! hNo
    have hCut : G.boundaryOn A U = {e} := by
      ext f
      rw [Finset.mem_singleton]
      constructor
      · intro hf
        obtain ⟨c,hc⟩ := G.exists_crossIncidence hf
        have hcD := Finset.mem_sdiff.mp (hUsub hc.2.1)
        have hj := (hU _).mp hc.2.1
        by_cases hfX : G.vertex f (!c) ∈ X
        · have hfY : G.vertex f (!c) ∈ Y := by
            by_contra hfnot
            have hi := G.branchLink_edge hc.1 c (hUsub hc.2.1)
              (Finset.mem_sdiff.mpr ⟨hfX,hfnot⟩ : G.vertex f (!c) ∈ D)
            exact hc.2.2 ((hU _).mpr (hj.trans G hi))
          have hcf : G.CrossIncidence A Y f (!c) := by
            refine ⟨hc.1,hfY,?_⟩
            simpa using hcD.2
          exact (hAtt e f b (!c) he hcf (by simpa using hj)).symm
        · have hfX' : G.CrossIncidence A X f c := ⟨hc.1,hcD.1,hfX⟩
          exact ((hNo f c hfX').2 hj).elim
      · intro hf
        subst f
        have hcd : G.CrossIncidence A U e (!b) := by
          refine ⟨he.1,hud,?_⟩
          simpa using (fun hz : G.vertex e b ∈ U =>
            (Finset.mem_sdiff.mp (hUsub hz)).2 he.2.1)
        exact hcd.mem_boundaryOn G
    exact (G.boundaryOn_card_ne_one_of_bridgeless hBr U) (by simp [hCut])
  · exact ⟨e,b,⟨he.1,hYX he.2.1,hX⟩,Or.inl ⟨rfl,he.2.1⟩⟩

theorem boundaryOn_card_le_of_unique_branches {A : Finset E} {X Y : Finset V}
    (hYX : Y ⊆ X) (hBr : G.BridgelessOn A)
    (hAtt : ∀ e f b c, G.CrossIncidence A Y e b → G.CrossIncidence A Y f c →
      G.BranchLink A (X \ Y) (G.vertex e (!b)) (G.vertex f (!c)) → e = f) :
    (G.boundaryOn A Y).card ≤ (G.boundaryOn A X).card := by
  classical
  let I := ↥(G.boundaryOn A Y)
  let J := ↥(G.boundaryOn A X)
  choose bit hbit using fun e : I => G.exists_crossIncidence e.property
  choose out tag hout hout' using fun e : I => G.find_branch_exit hYX hBr hAtt (hbit e)
  let f : I → J := fun e => ⟨out e, (hout e).mem_boundaryOn G⟩
  have hinj : Function.Injective f := by
    intro e₁ e₂ h
    have heq : out e₁ = out e₂ := congrArg Subtype.val h
    have htag : tag e₁ = tag e₂ := (hout e₁).bit_unique G (heq.symm ▸ hout e₂)
    have hept : G.vertex (out e₁) (tag e₁) = G.vertex (out e₂) (tag e₂) := by rw [heq,htag]
    apply Subtype.ext
    rcases hout' e₁ with ⟨h1,hM⟩ | h1 <;> rcases hout' e₂ with ⟨h2,hN⟩ | h2
    · exact h1.symm.trans (heq.trans h2)
    · exact ((Finset.mem_sdiff.mp h2.2.choose).2 (hept ▸ hM)).elim
    · exact ((Finset.mem_sdiff.mp h1.2.choose).2 (hept.symm ▸ hN)).elim
    · have hp := h1.trans G (hept.symm ▸ h2.symm G)
      exact hAtt _ _ _ _ (hbit _) (hbit _) hp
  have h := Fintype.card_le_of_injective f hinj
  change Fintype.card ↥(G.boundaryOn A Y) ≤ Fintype.card ↥(G.boundaryOn A X) at h
  rwa [Fintype.card_coe,Fintype.card_coe] at h

end Flow8.SignedGraph
