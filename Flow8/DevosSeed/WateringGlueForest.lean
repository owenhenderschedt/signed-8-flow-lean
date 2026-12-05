import Flow8.DevosSeed.WateringGlueBase
import Flow8.DevosSeed.UnbalancedCircuits

/-! A forest in the concrete multigraph has a leaf available in each
nonempty restriction. This excludes loops and also excludes two distinct
parallel edges forming a circuit. -/

namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

def ForestOn (A : Finset E) : Prop :=
  ∀ C ⊆ A, ∀ X : Finset V, ¬ G.CircuitOn C X

theorem ForestOn.mono {A B : Finset E} (h : G.ForestOn A) (hBA : B ⊆ A) : G.ForestOn B :=
  fun _ hC X => h _ (hC.trans hBA) X

theorem ForestOn.not_reachable_after_erasing {A : Finset E} (h : G.ForestOn A)
    {e : E} (he : e ∈ A) :
    ¬ (G.underlyingOn (↑(A.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true) := by
  intro hr
  obtain ⟨p,hpv,hpe,hpA⟩ := G.exists_actual_path_of_reachable (A.erase e) hr
  have hn : e ∉ p.edges := fun hh => (Finset.mem_erase.mp (hpA e hh)).1 rfl
  have hC : insert e p.edges.toFinset ⊆ A := by
    intro f hf
    rcases Finset.mem_insert.mp hf with h | h
    · exact h.symm ▸ he
    · exact (Finset.mem_erase.mp (hpA f (List.mem_toFinset.mp h))).2
  exact h _ hC _ (G.circuitOn_insert_closing e p hpv hpe hn)

theorem ForestOn.loopless {A : Finset E} (h : G.ForestOn A) {e : E} (he : e ∈ A) :
    G.vertex e false ≠ G.vertex e true := by
  intro hl
  exact ForestOn.not_reachable_after_erasing G h he (hl ▸ .refl _)

theorem ForestOn.leaf_edge [Fintype V] {A : Finset E} (hF : G.ForestOn A) (hA : A.Nonempty) :
    ∃ e ∈ A, G.vertex e false ≠ G.vertex e true ∧
      ∃ b : Bool, G.supportDegree (A.erase e) (G.vertex e b) = 0 := by
  classical
  let candidates : Set (Finset V) := {S | ∃ (u v : V) (p : G.ActualWalk u v),
    p.vertices.toFinset = S ∧ p.vertices.Nodup ∧ p.edges ≠ [] ∧ ∀ e ∈ p.edges, e ∈ A}
  have hn : candidates.Nonempty := by
    obtain ⟨e,he⟩ := hA
    let p : G.ActualWalk (G.vertex e false) (G.vertex e true) :=
      .cons e false (.nil _)
    refine ⟨p.vertices.toFinset, _, _, p, rfl, ?_, ?_, ?_⟩
    · simp [p,Walk.vertices, ForestOn.loopless G hF he]
    · simp [p,Walk.edges]
    · intro f hf
      have hh : f = e := by simpa [p,Walk.edges] using hf
      rwa [hh]
  obtain ⟨S,hS⟩ := candidates.toFinite.exists_maximal hn
  obtain ⟨u,v,p,hV,hnod,hpn,hmem⟩ :
      ∃ (u v : V) (p : G.ActualWalk u v), p.vertices.toFinset = S ∧ p.vertices.Nodup ∧
        p.edges ≠ [] ∧ ∀ e ∈ p.edges, e ∈ A := hS.prop
  cases p with
  | nil => exact (hpn rfl).elim
  | @cons e b v t =>
    let p : G.ActualWalk (G.vertex e b) v := .cons e b t
    let x := G.vertex e b
    have he : e ∈ A := hmem e List.mem_cons_self
    have ht : x ∉ t.vertices := (List.nodup_cons.mp hnod).1
    have hxS : x ∈ S := hV ▸ List.mem_toFinset.mpr p.start_mem_vertices
    refine ⟨e,he,ForestOn.loopless G hF he,b,?_⟩
    unfold supportDegree
    refine Finset.sum_eq_zero fun f hf => ?_
    have hno (j : Bool) : G.vertex f j ≠ x := by
      intro hfx
      let y := G.vertex f (!j)
      have hfA : f ∈ A := (Finset.mem_erase.mp hf).2
      have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
      have hfp : f ∉ p.edges := by
        intro h
        rcases List.mem_cons.mp h with h | h
        · exact hfe h
        · exact ht (hfx ▸ t.end_mem_vertices_of_edge h j)
      by_cases hy : y ∈ S
      · have hyP : y ∈ p.vertices := List.mem_toFinset.mp (hV.symm ▸ hy)
        have heA : ∀ d ∈ p.edges, d ∈ A.erase f := fun d hd =>
          Finset.mem_erase.mpr ⟨fun h => hfp (h ▸ hd),hmem d hd⟩
        have hvA : ∀ v ∈ p.vertices, v ∈ S := fun v hv => hV ▸ List.mem_toFinset.mpr hv
        have hr := G.actual_walk_reachable_inside p (A.erase f) S heA hvA y hyP
        let incl : ((G.underlyingOn (↑(A.erase f) : Set E)).induce (↑S : Set V)) →g
            G.underlyingOn (↑(A.erase f) : Set E) := ⟨Subtype.val,id⟩
        have hr' : (G.underlyingOn (↑(A.erase f) : Set E)).Reachable x y := hr.map incl
        have hcontra := ForestOn.not_reachable_after_erasing G hF hfA
        apply hcontra
        cases j
        · simpa [y,hfx] using hr'
        · simpa [y,hfx] using hr'.symm
      · have hyV : y ∉ p.vertices := fun hh => hy (hV ▸ List.mem_toFinset.mpr hh)
        have hnotj : G.vertex f (!(!j)) = x := by simpa using hfx
        let pp : G.ActualWalk y v := .cons f (!j) (p.cast hnotj.symm rfl)
        have hpV : pp.vertices = y :: p.vertices := by simp [pp, Walk.vertices, y]
        have hpE : pp.edges = f :: p.edges := by simp [pp, Walk.edges]
        have hnew : insert y S ∈ candidates := by
          refine ⟨y,v,pp,?_,?_,?_,?_⟩
          · rw [hpV, List.toFinset_cons, hV]
          · rw [hpV]
            exact List.nodup_cons.mpr ⟨hyV,hnod⟩
          · rw [hpE]
            simp
          · intro d hd
            rw [hpE] at hd
            rcases List.mem_cons.mp hd with rfl | hh
            · exact hfA
            · exact hmem d hh
        exact hy (hS.2 hnew (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
    change G.incidenceDegree f x = 0
    simp [incidenceDegree,hno false,hno true]

theorem ForestOn.leafPeelable [Fintype V] {A : Finset E} (h : G.ForestOn A) :
    G.LeafPeelable A :=
  fun _ hBA hB => ForestOn.leaf_edge G (ForestOn.mono G h hBA) hB

/-- Forest waterings can always be chosen without a binary support. -/
theorem watering_zero_binary_of_forest [Fintype V] {A : Finset E}
    (hF : G.ForestOn A) (hmax : ∀ v, G.supportDegree A v ≤ 3) :
    ∃ w : G.WateringOn A, w.binarySupport = ∅ :=
  G.watering_zero_binary_of_leafPeelable A (ForestOn.leafPeelable G hF) hmax

end Flow8.SignedGraph
