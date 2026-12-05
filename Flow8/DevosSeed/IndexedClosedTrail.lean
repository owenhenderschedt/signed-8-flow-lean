import Flow8.DevosSeed.CircularCrossings
import Flow8.DevosSeed.IndexedCircuit

/-! The literal order of a nonempty closed trail is a circular indexing
under the subcubic bound. This retains an external facial order. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

lemma CircuitOn.card_edges_eq_card_vertices {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) : C.card = X.card := by
  classical
  have hI : G.edgesInside C X = C := (Finset.filter_subset _ _).antisymm hC.inside
  have hB : G.boundaryOn C X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he',h⟩ := G.mem_boundaryOn.mp he
    have hh := (G.mem_edgesInside.mp (hC.inside he')).2
    exact h (propext ⟨fun _ => hh.2,fun _ => hh.1⟩)
  have hd := G.sum_subgraphDegree_eq_inside_boundary C X
  rw [hI,hB,Finset.card_empty,add_zero] at hd
  have hS : ∑ v ∈ X, G.subgraphDegree C v = ∑ _v ∈ X, (2 : ℕ) :=
    Finset.sum_congr rfl (fun v hv => hC.degree v hv)
  rw [hS,Finset.sum_const,smul_eq_mul] at hd
  omega

/-- The list of edges and the vertices before the closing repetition form
a concrete circular frame in exactly that order. -/
theorem exists_circularFrame_of_closed_trail {A : Finset E} {u : V} (p : G.ActualWalk u u)
    (hNon : p.edges ≠ []) (hE : p.edges.Nodup) (hA : ∀ e ∈ p.edges, e ∈ A)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ D : CircularFrame G,
      (List.ofFn D.e = p.edges) ∧ (List.ofFn D.v = p.vertices.dropLast) := by
  classical
  let n := p.edges.length
  have hLen : p.vertices.length = n + 1 := p.length_vertices_eq_length_edges_succ
  have hPos : 0 < n := by simpa [n,List.length_pos_iff] using hNon
  let v : Fin n → V := fun i => p.vertices[i.val]'(by omega)
  let e : Fin n → E := fun i => p.edges[i.val]
  have he : Function.Injective e := List.nodup_iff_injective_get.mp hE
  have hV : Finset.univ.image v = p.vertices.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩
      exact List.getElem_mem (l := p.vertices) _
    · intro hx
      obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hx
      by_cases hi' : i < n
      · exact ⟨⟨i,hi'⟩,heq⟩
      · have he' : i = n := by omega
        subst i
        refine ⟨⟨0,hPos⟩,?_⟩
        change p.vertices[0]'(by omega) = x
        rw [p.vertices_getElem_zero,← heq]
        exact p.vertices_getElem_length_edges.symm
  have hc := G.circuitOn_of_nonempty_closed_trail_subcubic p hNon hE hA hMax
  have hCnt := hc.card_edges_eq_card_vertices G
  rw [List.toFinset_card_of_nodup hE,← hV] at hCnt
  have hv : Function.Injective v := by
    intro i j hij
    have hC' : (Finset.univ.image v).card = (Finset.univ : Finset (Fin n)).card := by
      rw [← hCnt,Finset.card_univ,Fintype.card_fin]
    exact Finset.card_image_iff.mp hC' (Finset.mem_univ i) (Finset.mem_univ j) hij
  refine ⟨⟨n,hPos,v,e,hv,he,?_⟩,?_,?_⟩
  · intro i
    obtain ⟨b,h₁,h₂⟩ := p.exists_getElem_edge_orientation i.val i.isLt
    refine ⟨b,h₁,?_⟩
    by_cases h : i.val + 1 = n
    · have hh : (next i).val = 0 := by simp [next,h]
      have hL : p.vertices[i.val+1]'(by omega) = u := by
        simpa only [h] using p.vertices_getElem_length_edges
      have hN : v (next i) = u := by simpa only [v,hh] using p.vertices_getElem_zero
      exact h₂.trans (hL.trans hN.symm)
    · have hh : (next i).val = i.val + 1 := by simp [next,h]
      simpa only [v,hh] using h₂
  · exact List.ofFn_getElem
  · apply List.ext_getElem
    · simpa [hLen] using rfl
    · intro i hi hj
      simp [v,List.getElem_dropLast]

end Flow8.SignedGraph
