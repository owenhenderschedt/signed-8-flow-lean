import Flow8.DevosSeed.ClaimThreePaths

/-! Without an unbalanced theta, deleting the edges of an unbalanced
circuit separates each of that circuit's vertices. -/
namespace Flow8.SignedGraph

open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem eq_of_reachable_sdiff_circuit_of_no_theta
    {B C : Finset E} {X : Finset V}
    (hTheta : ¬ G.UnbalancedThetaOn B) (hCB : C ⊆ B)
    (hC : G.CircuitOn C X) (hNeg : ¬ G.BalancedOn C)
    {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (h : (G.underlyingOn (↑(B \ C) : Set E)).Reachable u v) : u = v := by
  classical
  by_contra hneq
  obtain ⟨p,hV,hE,hp⟩ := G.exists_actual_path_of_reachable (B \ C) h
  cases p with
  | nil => exact hneq rfl
  | @cons e b y t =>
    let z := G.vertex e (!b)
    have hZ : z ∈ t.vertices := t.start_mem_vertices
    have hUz : G.vertex e b ≠ z := fun h => (List.nodup_cons.mp hV).1 (h.symm ▸ hZ)
    obtain ⟨hee,heC⟩ := Finset.mem_sdiff.mp (hp e List.mem_cons_self)
    by_cases hz : z ∈ X
    · let q : G.ActualWalk (G.vertex e b) z := .cons e b (.nil _)
      refine hTheta ⟨C,X,hCB,hC,hNeg,_,_,q,hu,hz,hUz,?_,?_,?_,?_⟩
      · change List.Nodup [G.vertex e b,z]
        simp [hUz]
      · simp [q,Walk.edges]
      · intro f hf
        have heq : f = e := by simpa [q,Walk.edges] using hf
        exact heq.symm ▸ ⟨hee,heC⟩
      · intro x hx _
        change x ∈ [G.vertex e b,z] at hx
        simpa using hx
    · obtain ⟨w,q,hw,hqV,hqE,hqX,_,_,_,_,_⟩ := t.exists_first_hit X hz hv
      have hw' := (List.nodup_cons.mp hV).1
      have he' := (List.nodup_cons.mp hE).1
      have hUq : G.vertex e b ∉ q.vertices := fun hx => hw' (hqV.subset hx)
      have hU : G.vertex e b ≠ w := fun h => hUq (h.symm ▸ q.end_mem_vertices)
      have hWhy : e ∉ q.edges := fun he => he' (hqE.subset he)
      let r : G.ActualWalk (G.vertex e b) w := .cons e b q
      refine hTheta ⟨C,X,hCB,hC,hNeg,_,_,r,hu,hw,hU,
        List.nodup_cons.mpr ⟨hUq,hqV.nodup (List.nodup_cons.mp hV).2⟩,
        List.nodup_cons.mpr ⟨hWhy,hqE.nodup (List.nodup_cons.mp hE).2⟩,?_,?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | ht
        · exact ⟨hee,heC⟩
        · exact Finset.mem_sdiff.mp (hp f (List.mem_cons_of_mem _ (hqE.subset ht)))
      · intro x hx hxX
        rcases List.mem_cons.mp hx with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (hqX x ht hxX)

end Flow8.SignedGraph
