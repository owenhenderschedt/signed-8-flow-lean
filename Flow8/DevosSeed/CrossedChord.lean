import Flow8.DevosSeed.ConcreteSplice
import Flow8.DevosSeed.ClaimFiveEven

/-! The forbidden-circuit certificate used in Claim 11 and in the first
case of the final step. The perimeter detour only changes the positive
path between the two prescribed diagonal endpoints. -/

namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem compatible_positive_ends_eq {s : V → ℤ} {e : E}
    (hp : ¬ G.negative e) (h : G.compatible s e) (b : Bool) :
    s (G.vertex e b) = s (G.vertex e (!b)) := by
  unfold negative at hp
  unfold compatible at h
  cases b <;> cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
    simp [sign,h0,h1] at hp h ⊢ <;> omega

theorem compatible_negative_ends_neg {s : V → ℤ} {e : E}
    (hn : G.negative e) (h : G.compatible s e) (b : Bool) :
    s (G.vertex e b) = - s (G.vertex e (!b)) := by
  unfold negative at hn
  unfold compatible at h
  cases b <;> cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
    simp [sign,h0,h1] at hn h ⊢ <;> omega

theorem compatible_positive_walk_eq {u v : V} (p : G.ActualWalk u v) {s : V → ℤ}
    (hp : ∀ e ∈ p.edges, ¬ G.negative e ∧ G.compatible s e) : s u = s v := by
  induction p with
  | nil => rfl
  | cons e b t ih =>
    have h := hp e List.mem_cons_self
    exact (G.compatible_positive_ends_eq h.1 h.2 b).trans
      (ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)))

/-- Either orientation of the closing edge may be used. -/
theorem circuitOn_close_actual_walk (e : E) (i : Bool)
    (p : G.ActualWalk (G.vertex e i) (G.vertex e (!i)))
    (hp : p.vertices.Nodup) (he : e ∉ p.edges) :
    G.CircuitOn (insert e p.edges.toFinset) p.vertices.toFinset := by
  cases i
  · exact G.circuitOn_insert_closing e p hp (p.edges_nodup_of_vertices_nodup hp) he
  · let q := p.reverse
    have hq : q.vertices.Nodup := by simpa [q] using hp
    have he' : e ∉ q.edges := by simpa [q] using he
    have hk : G.CircuitOn (insert e q.edges.toFinset) q.vertices.toFinset :=
      G.circuitOn_insert_closing e q hq (q.edges_nodup_of_vertices_nodup hq) he'
    have hE : q.edges.toFinset = p.edges.toFinset := by ext f; simp [q]
    have hV : q.vertices.toFinset = p.vertices.toFinset := by ext v; simp [q]
    exact Eq.mp (congrArg₂ (fun D Y => G.CircuitOn (insert e D) Y) hE hV) hk

/-- A cycle through both negative edges, with one degree-two vertex and
a positive chord to its positive tail, is a forbidden removable circuit.
The closing edge is negative, and the other negative edge belongs to the
stem. This accounts for the sign of the chord without drawing the cycle. -/
theorem exists_forbidden_crossed_chord
    (A : Finset E) (cl nd chord : E) (i j : Bool) (u w y : V)
    (stem : G.ActualWalk (G.vertex cl i) u)
    (tail : G.ActualWalk u (G.vertex cl (!i)))
    (hcl : cl ∈ A) (hne : cl ≠ nd)
    (hNeg : ∀ e ∈ A, G.negative e ↔ e = cl ∨ e = nd)
    (hSt : ∀ e ∈ stem.edges, e ∈ A) (hTl : ∀ e ∈ tail.edges, e ∈ A)
    (hNd : nd ∈ stem.edges) (hPos : ∀ e ∈ tail.edges, ¬ G.negative e)
    (hSV : stem.vertices.Nodup) (hTV : tail.vertices.Nodup)
    (hTogether : ∀ v ∈ stem.vertices, v ∈ tail.vertices → v = u)
    (hclS : cl ∉ stem.edges) (hclT : cl ∉ tail.edges)
    (hy : y ∈ stem.vertices) (hyD : G.subgraphDegree A y = 2)
    (hch : chord ∈ A) (hchP : ¬ G.negative chord)
    (hchS : chord ∉ stem.edges) (hchT : chord ∉ tail.edges)
    (hch0 : G.vertex chord j = G.vertex cl i) (hch1 : G.vertex chord (!j) = w)
    (hw : w ∈ tail.vertices) :
    ∃ C X, G.RemovableCircuitOn A C X ∧
      G.BalancedOn (G.outsideSupport A X) ∧ G.negativeParityOn C = 0 := by
  classical
  let p := stem.append tail
  let C := insert cl p.edges.toFinset
  let X := p.vertices.toFinset
  have hp : p.vertices.Nodup := stem.append_vertices_nodup tail hSV hTV hTogether
  have hm : ∀ e ∈ p.edges, e ∈ A := by
    intro e he
    rw [show p.edges = stem.edges ++ tail.edges from Walk.edges_append _ _, List.mem_append] at he
    exact he.elim (hSt e) (hTl e)
  have hc : cl ∉ p.edges := by simp [p, hclS,hclT]
  have hCircuit : G.CircuitOn C X := G.circuitOn_close_actual_walk cl i p hp hc
  have hCA : C ⊆ A := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hcl
    · exact hm e (List.mem_toFinset.mp he)
  have hclC : cl ∈ C := Finset.mem_insert_self _ _
  have hndC : nd ∈ C :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp [p,hNd]))
  have hchC : chord ∉ C := by
    intro h
    rcases Finset.mem_insert.mp h with hh|hh
    · exact hchP ((hNeg chord hch).mpr (Or.inl hh))
    · have h0 : chord ∈ p.edges := List.mem_toFinset.mp hh
      simpa [p, hchS,hchT] using h0
  have hExact : C.filter G.negative = {cl,nd} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun ⟨he,hn⟩ => (hNeg e (hCA he)).mp hn
    · intro h
      have he : e ∈ C := h.elim (fun h => h.symm ▸ hclC) (fun h => h.symm ▸ hndC)
      exact ⟨he,(hNeg e (hCA he)).mpr h⟩
  have hPar : G.negativeParityOn C = 0 := by
    rw [negativeParityOn,hExact]
    simp [hne, show (2 : ZMod 2) = 0 by decide]
  have hBal : G.BalancedOn C := by
    by_contra hn
    have hh := hCircuit.negativeParity_one_of_unbalanced G hn
    rw [hPar] at hh
    exact zero_ne_one hh
  have hv0 : G.vertex cl i ∈ X := List.mem_toFinset.mpr p.start_mem_vertices
  have hwX : w ∈ X := List.mem_toFinset.mpr ((Walk.mem_vertices_append stem tail w).mpr (Or.inr hw))
  have hyX : y ∈ X := List.mem_toFinset.mpr ((Walk.mem_vertices_append stem tail y).mpr (Or.inl hy))
  have hTailC (e : E) (he : e ∈ tail.edges) : e ∈ C :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp [p,he]))
  obtain ⟨s,hs,hcomp⟩ := hBal
  have hi : ¬ G.compatible s chord := by
    intro h
    obtain ⟨left,right,ht⟩ := tail.exists_splitAt hw
    have hR (e : E) (he : e ∈ right.edges) : e ∈ tail.edges := by
      rw [ht,Walk.edges_append,List.mem_append]
      exact Or.inr he
    have hes := G.compatible_positive_walk_eq right (fun e he =>
      ⟨hPos e (hR e he), hcomp e (hTailC e (hR e he))⟩)
    have hn := G.compatible_negative_ends_neg
      ((hNeg cl hcl).mpr (Or.inl rfl)) (hcomp cl hclC) i
    have hc := G.compatible_positive_ends_eq hchP h j
    rw [hch0,hch1] at hc
    rcases hs (G.vertex cl (!i)) with hh|hh <;> omega
  have hchI : chord ∈ G.incompatibleInside A X s := by
    have h0 : G.vertex chord j ∈ X := hch0.symm ▸ hv0
    have h1 : G.vertex chord (!j) ∈ X := hch1.symm ▸ hwX
    apply Finset.mem_filter.mpr
    refine ⟨G.mem_edgesInside.mpr ⟨hch, ?_⟩, hi⟩
    cases j
    · exact ⟨h0,h1⟩
    · exact ⟨h1,h0⟩
  have hF0 : 1 ≤ (G.incompatibleInside A X s).card := Finset.card_pos.mpr ⟨chord,hchI⟩
  have hF1 : 1 ≤ (X.filter fun v => G.subgraphDegree A v = 2).card :=
    Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hyX,hyD⟩⟩
  have hRem : G.RemovableCircuitOn A C X :=
    ⟨hCA,hCircuit,Or.inr ⟨s,hs,hcomp,by omega⟩⟩
  have hOut : G.BalancedOn (G.outsideSupport A X) := by
    refine ⟨fun _ => 1,fun _ => Or.inl rfl,?_⟩
    intro e he
    have hNo : ¬ G.negative e := by
      intro hn
      have h := (hNeg e (G.outsideSupport_subset A X he)).mp hn
      have heC : e ∈ C := h.elim (fun h => h.symm ▸ hclC) (fun h => h.symm ▸ hndC)
      exact (G.circuitShore_of_circuitOn hCircuit hCA).not_mem_outside heC he
    unfold negative at hNo
    cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
      simp [compatible,sign,h0,h1] at hNo ⊢
  exact ⟨C,X,hRem,hOut,hPar⟩

end Flow8.SignedGraph
