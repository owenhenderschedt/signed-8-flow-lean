import Flow8.DevosSeed.ClaimNineAvoidRim
import Flow8.DevosSeed.CircularSpliceCyclic
import Flow8.DevosSeed.AlternationAdjacent

/-! The adjacency certificate from the terminal ordering yields a
balanced concrete circuit through both links and every negative port. -/

namespace Flow8.DevosSeed.LinkageObstruction.SignedRim

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {k : ℕ} (S : SignedRim G A k)

noncomputable def oriented (i : Fin k) (b : Bool) : S.rim.OddLink A (S.pos (i,b)) (S.pos (i,!b)) := by
  cases b
  · exact S.oddLink i
  · exact (S.oddLink i).reverse

@[simp] lemma mem_oriented_edges (i : Fin k) (b : Bool) (e : E) :
    e ∈ (S.oriented i b).walk.edges ↔ e ∈ (S.link i).edges := by
  cases b
  · rfl
  · change e ∈ (S.link i).reverse.edges ↔ _
    rw [edges_reverse,List.mem_reverse]

@[simp] lemma mem_oriented_vertices (i : Fin k) (b : Bool) (v : V) :
    v ∈ (S.oriented i b).walk.vertices ↔ v ∈ (S.link i).vertices := by
  cases b
  · rfl
  · change v ∈ (S.link i).reverse.vertices ↔ _
    rw [vertices_reverse,List.mem_reverse]

lemma same_link_pos_ne (i : Fin k) (b : Bool) : S.pos (i,b) ≠ S.pos (i,!b) := by
  intro h
  have hh := congrArg Prod.snd (S.pos_inj h)
  cases b <;> contradiction

lemma different_link_pos_ne {i j : Fin k} (hij : i ≠ j) (b c : Bool) : S.pos (i,b) ≠ S.pos (j,c) :=
  fun h => hij (congrArg Prod.fst (S.pos_inj h))

/-- The adjacent-splice case of Claim 9. No assumption about the sign of
an arbitrary outside edge is made. Every terminal is included so that
outside balance follows by even-support projection. -/
theorem oriented_adjacent_balanced_circuit {i j : Fin k} (hij : i ≠ j) (s t : Bool)
    (hB : InOpenCyclicArc (S.pos (i,s)) (S.pos (i,!s)) (S.pos (j,t)))
    (hD : ¬ InOpenCyclicArc (S.pos (i,s)) (S.pos (i,!s)) (S.pos (j,!t)))
    (hGap₀ : ∀ x, ¬ InOpenCyclicArc (S.pos (i,s)) (S.pos (j,t)) (S.pos x))
    (hGap₁ : ∀ x, ¬ InOpenCyclicArc (S.pos (i,!s)) (S.pos (j,!t)) (S.pos x))
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ C X, C ⊆ A ∧ G.CircuitOn C X ∧ G.negativeParityOn C = 0 ∧
      (∀ v ∈ S.interior i ∪ S.interior j, v ∈ X) ∧ (∀ t, S.terminal t ∈ X) ∧
      ∀ x, (ArcVertexIndex (S.pos (j,t)) (S.pos (i,!s)) x ∨
        ArcVertexIndex (S.pos (j,!t)) (S.pos (i,s)) x) → S.rim.v x ∈ X := by
  classical
  let a := S.pos (i,s)
  let b := S.pos (j,t)
  let c := S.pos (i,!s)
  let d := S.pos (j,!t)
  let p := S.oriented i s
  let q := S.oriented j t
  have hDis : List.Disjoint p.walk.edges q.walk.edges :=
    fun e he hf => S.link_disjoint i j hij ((S.mem_oriented_edges i s e).mp he) ((S.mem_oriented_edges j t e).mp hf)
  obtain ⟨C,X,hCA,hC,hCE,hCX⟩ := S.rim.splice_crossed_links_cyclic
    (S.different_link_pos_ne hij s t) (S.same_link_pos_ne i s)
    (S.different_link_pos_ne hij s (!t)) (S.different_link_pos_ne hij (!s) (!t))
    hB hD p.walk q.walk (p.walk.edges_nodup_of_vertices_nodup p.nodup) (q.walk.edges_nodup_of_vertices_nodup q.nodup)
    S.rim_in p.supported q.supported p.off_edges q.off_edges hDis hMax
  have hInterior (v : V) (hv : v ∈ S.interior i ∪ S.interior j) : v ∈ X := by
    apply (hCX v).mpr
    rcases Finset.mem_union.mp hv with hi | hj
    · exact Or.inl ((S.mem_oriented_vertices i s v).mpr ((S.mem_interior i v).mp hi).1)
    · exact Or.inr (Or.inl ((S.mem_oriented_vertices j t v).mpr ((S.mem_interior j v).mp hj).1))
  have hTerminal (x : Fin k × Bool) : S.terminal x ∈ X := by
    apply (hCX _).mpr
    refine Or.inr (Or.inr ⟨S.pos x,?_,rfl⟩)
    obtain ⟨h₁,h₂,h₃⟩ := rotated_linear_order S.pos S.pos_inj hij s t hB hD
    let R := rotateEquiv a
    have hv (y z : Fin S.rim.n) : ArcVertexIndex (R.symm y) (R.symm z) (R.symm (S.pos x)) ↔
        ArcVertexIndex y z (S.pos x) := by
      have h := arcVertexIndex_rotate a (R.symm y) (R.symm z) (R.symm (S.pos x))
      change ArcVertexIndex (R (R.symm y)) (R (R.symm z)) (R (R.symm (S.pos x))) ↔ _ at h
      simpa only [Equiv.apply_symm_apply] using h.symm
    have ho (y z : Fin S.rim.n) : InOpenCyclicArc (R.symm y) (R.symm z) (R.symm (S.pos x)) ↔
        InOpenCyclicArc y z (S.pos x) := by
      have h := inOpenCyclicArc_rotate a (R.symm y) (R.symm z) (R.symm (S.pos x))
      change InOpenCyclicArc (R (R.symm y)) (R (R.symm z)) (R (R.symm (S.pos x))) ↔ _ at h
      simpa only [Equiv.apply_symm_apply] using h.symm
    have hG₀ := fun h => hGap₀ x ((ho a b).mp h)
    have hG₁ := fun h => hGap₁ x ((ho c d).mp h)
    exact (or_congr (hv b c) (hv d a)).mp (in_kept_closed_arcs h₁ h₂ h₃ hG₀ hG₁)
  obtain ⟨e,he,hEN,hOnlyE⟩ := S.link_negative i
  obtain ⟨f,hf,hFN,hOnlyF⟩ := S.link_negative j
  have he' := (S.mem_oriented_edges i s e).mpr he
  have hf' := (S.mem_oriented_edges j t f).mpr hf
  have hne : e ≠ f := fun h => hDis he' (h.symm ▸ hf')
  have hNeg : C.filter G.negative = {e,f} := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,hCE]
    constructor
    · rintro ⟨hG,hGN⟩
      rcases hG with hG | hG | ⟨x,_,rfl⟩
      · exact Or.inl (hOnlyE g ((S.mem_oriented_edges _ _ _).mp hG) hGN)
      · exact Or.inr (hOnlyF g ((S.mem_oriented_edges _ _ _).mp hG) hGN)
      · exact (S.rim_positive _ (S.rim.edge_mem x) hGN).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl he',hEN⟩
      · exact ⟨Or.inr (Or.inl hf'),hFN⟩
  have hParity : G.negativeParityOn C = 0 := by
    unfold negativeParityOn
    rw [hNeg,Finset.card_pair hne]
    decide
  exact ⟨C,X,hCA,hC,hParity,hInterior,hTerminal,fun x hx => (hCX _).mpr (Or.inr (Or.inr ⟨x,hx,rfl⟩))⟩

theorem adjacent_balanced_circuit {i j : Fin k} (hij : i ≠ j)
    (hAdj : AdjacentLinks S.pos i j) (hMax : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ C X, C ⊆ A ∧ G.CircuitOn C X ∧ G.negativeParityOn C = 0 ∧
      (∀ v ∈ S.interior i ∪ S.interior j, v ∈ X) ∧ ∀ t, S.terminal t ∈ X := by
  obtain ⟨s,t,hB,hD,hGap₀,hGap₁⟩ := hAdj
  obtain ⟨C,X,hCA,hC,hPar,hIn,hTerm,_⟩ := S.oriented_adjacent_balanced_circuit hij s t hB hD hGap₀ hGap₁ hMax
  exact ⟨C,X,hCA,hC,hPar,hIn,hTerm⟩

end Flow8.DevosSeed.LinkageObstruction.SignedRim
