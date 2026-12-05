import Flow8.DevosSeed.LLZEar
import Flow8.DevosSeed.ContractReachability
import Flow8.DevosSeed.ClaimSeven

/-! Project routes onto a circuit when every other component has at
most one attachment. Each concrete circuit edge retains its own ID. -/
namespace Flow8.SignedGraph

open SimpleGraph
set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Every vertex that can reach a circuit vertex can do so without
traversing any edge of the circuit. -/
theorem exists_reachable_sdiff_to_circuit
    {B C : Finset E} {X : Finset V} (hC : G.CircuitOn C X)
    {u v : V} (hv : v ∈ X)
    (h : (G.underlyingOn (↑B : Set E)).Reachable u v) :
    ∃ w ∈ X, (G.underlyingOn (↑(B \ C) : Set E)).Reachable u w := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨_,hv,.refl _⟩
  | cons he _ ih =>
    obtain ⟨_,e,he,b,h₀,h₁⟩ := he
    by_cases hc : e ∈ C
    · have h := (G.mem_edgesInside.mp (hC.inside hc)).2
      refine ⟨_,?_,.refl _⟩
      cases b
      · exact h₀ ▸ h.1
      · exact h₀ ▸ h.2
    · obtain ⟨w,hw,hw'⟩ := ih hv
      refine ⟨w,hw,?_⟩
      have hstep := G.reachable_step_of_mem (B \ C) e (Finset.mem_sdiff.mpr ⟨he,hc⟩) b
      exact (h₀ ▸ h₁ ▸ hstep).trans hw'

/-- Once off-circuit components each meet the circuit at most once, a
projection fixes the circuit and collapses every off-circuit edge. -/
theorem exists_circuit_projection
    {B C : Finset E} {X : Finset V} (hC : G.CircuitOn C X)
    (hUnique : ∀ u ∈ X, ∀ v ∈ X,
      (G.underlyingOn (↑(B \ C) : Set E)).Reachable u v → u = v) :
    ∃ r : V → V, (∀ v, r v ∈ X) ∧ (∀ v ∈ X, r v = v) ∧
      (∀ e ∈ B \ C, r (G.vertex e false) = r (G.vertex e true)) ∧
      ∀ v, (∃ z ∈ X, (G.underlyingOn (↑B : Set E)).Reachable v z) →
        (G.underlyingOn (↑(B \ C) : Set E)).Reachable v (r v) := by
  classical
  let F := B \ C
  let Q := G.supportComponent F
  let q := G.supportComponentOf F
  obtain ⟨x,hx⟩ := hC.nonempty
  let hHit (w : Q) := ∃ v ∈ X, q v = w
  let r₀ (w : Q) := if hw : hHit w then hw.choose else x
  let r (v : V) := r₀ (q v)
  have hT (w : Q) : r₀ w ∈ X := by
    unfold r₀
    split
    · exact (Exists.choose_spec ‹hHit w›).1
    · exact hx
  have hQ (w : Q) (hw : hHit w) : q (r₀ w) = w := by
    simp only [r₀,dif_pos hw]
    exact (Exists.choose_spec hw).2
  have hF (v : V) (hv : hHit (q v)) :
      (G.underlyingOn (↑F : Set E)).Reachable v (r v) :=
    ConnectedComponent.exact (hQ _ hv).symm
  refine ⟨r,fun v => hT (q v),fun v hv => ?_,fun e he => ?_,fun v hv => ?_⟩
  · exact hUnique _ (hT _) _ hv (hF v ⟨v,hv,rfl⟩).symm
  · exact congrArg r₀ (ConnectedComponent.sound (G.reachable_step_of_mem F e he false))
  · obtain ⟨z,hz,hr⟩ := hv
    obtain ⟨a,ha,hA⟩ := G.exists_reachable_sdiff_to_circuit hC hz hr
    exact hF v ⟨a,ha,ConnectedComponent.sound hA.symm⟩

/-- Under a projection fixing the circuit, arbitrary edge deletions
commute with projection onto the surviving circuit edges. -/
theorem reachable_project_circuit {B C D : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (hDB : D ⊆ B) (r : V → V)
    (hFix : ∀ v ∈ X, r v = v)
    (hFlat : ∀ e ∈ B \ C, r (G.vertex e false) = r (G.vertex e true))
    {u v : V} (hp : (G.underlyingOn (↑D : Set E)).Reachable u v) :
    (G.underlyingOn (↑(D ∩ C) : Set E)).Reachable (r u) (r v) := by
  classical
  obtain ⟨p⟩ := hp
  induction p with
  | nil => exact .refl _
  | cons he p ih =>
    obtain ⟨_, e, he, b, h₀,h₁⟩ := he
    apply SimpleGraph.Reachable.trans _ ih
    rw [← h₀,← h₁]
    by_cases hc : e ∈ C
    · have hEnds := (G.mem_edgesInside.mp (hC.inside hc)).2
      cases b
      · change (G.underlyingOn (↑(D ∩ C) : Set E)).Reachable
          (r (G.vertex e false)) (r (G.vertex e true))
        rw [hFix _ hEnds.1,hFix _ hEnds.2]
        exact G.reachable_step_of_mem _ e (Finset.mem_inter.mpr ⟨he,hc⟩) false
      · change (G.underlyingOn (↑(D ∩ C) : Set E)).Reachable
          (r (G.vertex e true)) (r (G.vertex e false))
        rw [hFix _ hEnds.1,hFix _ hEnds.2]
        exact G.reachable_step_of_mem _ e (Finset.mem_inter.mpr ⟨he,hc⟩) true
    · have h := hFlat e (Finset.mem_sdiff.mpr ⟨hDB he,hc⟩)
      cases b
      · change (G.underlyingOn (↑(D ∩ C) : Set E)).Reachable
          (r (G.vertex e false)) (r (G.vertex e true))
        rw [h]
      · change (G.underlyingOn (↑(D ∩ C) : Set E)).Reachable
          (r (G.vertex e true)) (r (G.vertex e false))
        rw [h]

/-- If a simple path uses a bridge of its support, both ends of that path
are separated by the bridge as well. -/
theorem reachable_bridge_of_path_and_alternate
    {B : Finset E} {d : E} {u v : V}
    (p : G.ActualWalk u v) (hN : p.edges.Nodup) (hB : ∀ e ∈ p.edges, e ∈ B)
    (hd : d ∈ p.edges) (hAlt : (G.underlyingOn (↑(B.erase d) : Set E)).Reachable u v) :
    (G.underlyingOn (↑(B.erase d) : Set E)).Reachable
      (G.vertex d false) (G.vertex d true) := by
  classical
  induction p with
  | nil => exact (List.not_mem_nil hd).elim
  | @cons e b y t ih =>
    have hn := List.nodup_cons.mp hN
    have ht (f : E) (hf : f ∈ t.edges) : f ∈ B := hB f (List.mem_cons_of_mem _ hf)
    rcases List.mem_cons.mp hd with rfl | hd'
    · have hrem : ∀ f ∈ t.edges, f ∈ B.erase d := by
        intro f hf
        exact Finset.mem_erase.mpr ⟨fun he => hn.1 (he ▸ hf),ht f hf⟩
      have hT := G.reachable_of_actualWalk (B.erase d) t hrem
      have h := hAlt.trans hT.symm
      cases b
      · exact h
      · exact h.symm
    · have hne : e ≠ d := fun he => hn.1 (he.symm ▸ hd')
      have he : e ∈ B.erase d := Finset.mem_erase.mpr ⟨hne,hB e List.mem_cons_self⟩
      have hh := (G.reachable_step_of_mem (B.erase d) e he b).symm.trans hAlt
      exact ih hn.2 ht hd' hh

end Flow8.SignedGraph
