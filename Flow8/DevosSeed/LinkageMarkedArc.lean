import Flow8.DevosSeed.LinkageComplementArc
import Flow8.DevosSeed.ClaimFiveLinks

namespace Flow8.Remaining.Data.Walk

variable {V E : Type*} {ends : E → Bool → V}

/-- At an occurrence of an actual edge, split its walk into the portions
strictly before and after that edge. -/
theorem exists_split_at_edge {u v : V} (p : Walk ends u v) {e : E}
    (he : e ∈ p.edges) :
    ∃ (b : Bool) (l : Walk ends u (ends e b)) (r : Walk ends (ends e (!b)) v),
      p.edges = l.edges ++ e :: r.edges ∧
      (∀ x, x ∈ p.vertices ↔ x ∈ l.vertices ∨ x ∈ r.vertices) := by
  induction p with
  | nil => simp [edges] at he
  | @cons f b w t ih =>
    rcases List.mem_cons.mp he with h | h
    · subst e
      refine ⟨b,.nil _,t,rfl,?_⟩
      intro x
      simp [vertices]
    · obtain ⟨j,l,r,hs,hv⟩ := ih h
      refine ⟨j,.cons f b l,r,?_,?_⟩
      · simp only [edges,List.cons_append,hs]
      · intro x
        simp only [vertices,List.mem_cons,hv,or_assoc]

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Among three distinct attachments to a circuit, two admit a connecting
arc in the circuit which contains both specified edges. -/
theorem CircuitOn.exists_arc_containing_two_marks {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) {e f : E} (he : e ∈ C) (hf : f ∈ C) (hef : e ≠ f)
    (a : Fin 3 → V) (ha : ∀ i, a i ∈ X) (hInj : Function.Injective a) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ p : G.ActualWalk (a i) (a j),
      p.vertices.Nodup ∧ p.edges.Nodup ∧ p.edges.toFinset ⊆ C ∧ e ∈ p.edges ∧ f ∈ p.edges := by
  classical
  obtain ⟨w,_,hwE,hwS,hwV⟩ := hC.exists_open_path_any G he false
  have hfw : f ∈ w.edges := by
    rw [← List.mem_toFinset,hwS]
    exact Finset.mem_erase.mpr ⟨hef.symm,hf⟩
  obtain ⟨b,l,r,hSplit,hVert⟩ := w.exists_split_at_edge hfw
  let A := (C.erase e).erase f
  have hSplitN := hwE
  rw [hSplit,List.nodup_append',List.nodup_cons] at hSplitN
  have hlA : ∀ g ∈ l.edges, g ∈ A := by
    intro g hg
    have hgW : g ∈ w.edges := hSplit.symm ▸ List.mem_append_left _ hg
    have hgC : g ∈ C.erase e := hwS ▸ List.mem_toFinset.mpr hgW
    exact Finset.mem_erase.mpr ⟨fun h => hSplitN.2.2 hg (by simp [h]),hgC⟩
  have hrA : ∀ g ∈ r.edges, g ∈ A := by
    intro g hg
    have hgW : g ∈ w.edges := hSplit.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hg)
    have hgC : g ∈ C.erase e := hwS ▸ List.mem_toFinset.mpr hgW
    exact Finset.mem_erase.mpr ⟨fun h => hSplitN.2.1.1 (h ▸ hg),hgC⟩
  let key : Fin 3 → Bool := fun i => decide (a i ∈ l.vertices)
  have hNo : ¬ Function.Injective key := by
    intro h
    have hc := Fintype.card_le_of_injective key h
    simp at hc
  obtain ⟨i,j,hkey,hij⟩ := Function.not_injective_iff.mp hNo
  have haW (k : Fin 3) : a k ∈ w.vertices := List.mem_toFinset.mp (hwV.symm ▸ ha k)
  have haL : a i ∈ l.vertices ↔ a j ∈ l.vertices := by
    unfold key at hkey
    exact decide_eq_decide.mp hkey
  have hp : (G.underlyingOn (↑A : Set E)).Reachable (a j) (a i) := by
    by_cases hi : a i ∈ l.vertices
    · exact (G.actual_walk_reachable_of_mem l hlA (haL.mp hi)).symm.trans
        (G.actual_walk_reachable_of_mem l hlA hi)
    · have hj : a j ∉ l.vertices := fun h => hi (haL.mpr h)
      exact (G.actual_walk_reachable_of_mem r hrA ((hVert _).mp (haW j) |>.resolve_left hj)).symm.trans
        (G.actual_walk_reachable_of_mem r hrA ((hVert _).mp (haW i) |>.resolve_left hi))
  obtain ⟨p,hpV,hpE,hpA⟩ := G.exists_actual_path_of_reachable A hp
  have hpC : p.edges.toFinset ⊆ C := fun x hx =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hpA x (List.mem_toFinset.mp hx)))
  obtain ⟨q,hqV,hqE,hq⟩ := hC.exists_complement_arc G
    (fun h => hij (hInj h.symm)) p hpV hpE hpC
  have hqC : q.edges.toFinset ⊆ C := hq ▸ Finset.sdiff_subset
  refine ⟨i,j,hij,q,hqV,hqE,hqC,?_ ,?_⟩
  · apply List.mem_toFinset.mp
    rw [hq]
    exact Finset.mem_sdiff.mpr ⟨he,fun h => (Finset.notMem_erase e C)
      (Finset.mem_of_mem_erase (hpA e (List.mem_toFinset.mp h)))⟩
  · apply List.mem_toFinset.mp
    rw [hq]
    exact Finset.mem_sdiff.mpr ⟨hf,fun h => (Finset.notMem_erase f _) (hpA f (List.mem_toFinset.mp h))⟩

end Flow8.SignedGraph
