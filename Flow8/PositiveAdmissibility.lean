import Flow8.LightCap

namespace Flow8.SignedGraph
universe u
variable {V E : Type u} (G : SignedGraph V E)
variable [Fintype V] [Fintype E] [DecidableEq V]

lemma endpoints_reachable_of_no_single_cut
    (hNo : ∀ S : Finset V, (G.boundary S).card ≠ 1) (e : E) :
    (G.underlyingOn {d | d ≠ e}).Reachable (G.vertex e false) (G.vertex e true) := by
  classical
  let A : Set E := {d | d ≠ e}
  let S : Finset V := Finset.univ.filter fun v => (G.underlyingOn A).Reachable (G.vertex e false) v
  have hS (v : V) : v ∈ S ↔ (G.underlyingOn A).Reachable (G.vertex e false) v := by simp [S]
  by_contra h
  have hb : G.vertex e true ∉ S := fun hv => h ((hS _).mp hv)
  have ha : G.vertex e false ∈ S := (hS _).mpr (.refl _)
  have hsub : G.boundary S ⊆ {e} := by
    intro f hf
    by_contra hne
    have hf' : f ∈ A := by simpa [A] using hne
    apply (G.mem_boundary_iff.mp hf)
    apply propext
    constructor <;> intro hv
    · exact (hS _).mpr (((hS _).mp hv).trans (G.edge_reachable A f hf' false))
    · exact (hS _).mpr (((hS _).mp hv).trans (G.edge_reachable A f hf' true))
  have he : e ∈ G.boundary S :=
    G.mem_boundary_iff.mpr (fun hp => hb (hp ▸ ha))
  have hEq : G.boundary S = {e} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr he)
  exact hNo S (by simp [hEq])

lemma sign_flip_of_positive (hpositive : ∀ e, ¬ G.negative e) (e : E) (b : Bool) :
    G.sign e b = -G.sign e (!b) := by
  have hn := hpositive e
  unfold negative at hn
  cases b <;> cases h₀ : G.outward e false <;> cases h₁ : G.outward e true <;>
    simp_all [sign]

private def positive_lift (hpositive : ∀ e, ¬ G.negative e) (A : Set E) :
    G.underlyingOn A →g G.signedCover A where
  toFun x := (x,true)
  map_rel' := by
    rintro x y ⟨hn,e,he,h,h₀,h₁⟩
    refine ⟨fun p => hn (congrArg Prod.fst p), e, he, h, h₀, h₁, ?_⟩
    simpa using G.sign_flip_of_positive hpositive e h

/-- Ordinary bridgeless graphs are flow-admissible. For each edge, use a
    path between its endpoints in the deletion to complete a circulation. -/
theorem flowAdmissible_of_positive_bridgeless (hpositive : ∀ e, ¬ G.negative e)
    (hNo : ∀ S : Finset V, (G.boundary S).card ≠ 1) : G.FlowAdmissible := by
  classical
  apply G.admissible_of_edge_witnesses
  intro e
  let A : Set E := {d | d ≠ e}
  have hr := (G.endpoints_reachable_of_no_single_cut hNo e).map (G.positive_lift hpositive A)
  obtain ⟨w⟩ := hr
  obtain ⟨f,hf,hnet⟩ := G.realizes_cover_walk A w
  let s := G.sign e false
  let x : E → ℤ := fun d => (if d = e then s else 0) + (-1) * f d
  refine ⟨x, ?_, ?_⟩
  · intro v
    change G.net (fun d => (if d = e then s else 0) + (-1) * f d) v = 0
    rw [G.net_add_smul, G.net_single, hnet]
    dsimp only [s]
    have h := G.sign_flip_of_positive hpositive e true
    simp only [Bool.not_true] at h
    change charge (G.vertex e false) (G.sign e false * G.sign e false) v +
        charge (G.vertex e true) (G.sign e true * G.sign e false) v +
        -1 * (charge (G.vertex e false) 1 v - charge (G.vertex e true) 1 v) = 0
    rw [h, neg_mul, G.sign_mul_self]
    by_cases hv₀ : v = G.vertex e false <;> by_cases hv₁ : v = G.vertex e true <;> simp only [charge, hv₀, hv₁, if_true, if_false] <;> (first | omega | split <;> omega)
  · have hz := hf e (by simp [A])
    rcases G.sign_eq e false with hs | hs <;> simp [x, s, hz, hs]

end Flow8.SignedGraph
