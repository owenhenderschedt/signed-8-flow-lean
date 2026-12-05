import Flow8.DevosSeed.SeriesCuts

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Include every marked edge in an even support. For each marked edge
it is enough to have an alternate route avoiding all the marked edges.
Their individual even supports combine by symmetric difference. -/
theorem evenOn_contains_of_alternates {A L : Finset E} (hLA : L ⊆ A)
    (hR : ∀ e ∈ L, (G.underlyingOn (↑(A \ L) : Set E)).Reachable
      (G.vertex e false) (G.vertex e true)) :
    ∃ C ⊆ A, G.EvenOn C ∧ L ⊆ C := by
  classical
  have core (S : Finset E) (hSL : S ⊆ L) :
      ∃ C ⊆ A, G.EvenOn C ∧ ∀ e ∈ L, e ∈ C ↔ e ∈ S := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨∅, Finset.empty_subset _, fun v => by simp [subgraphDegree], fun _ _ => Iff.rfl⟩
    | @insert e S he ih =>
      have heL : e ∈ L := hSL (Finset.mem_insert_self _ _)
      have heB : e ∉ A \ L := by simp [heL]
      obtain ⟨C,hCA,hC,hCmarks⟩ := ih (fun _ hx => hSL (Finset.mem_insert_of_mem hx))
      obtain ⟨D,hDA,hD,heD,hDsub⟩ :=
        G.exists_evenOn_of_alternate (hLA heL) Finset.sdiff_subset heB (hR e heL)
      have only (f : E) (hf : f ∈ L) : f ∈ D ↔ f = e := by
        constructor
        · intro hd
          rcases Finset.mem_insert.mp (hDsub hd) with h | h
          · exact h
          · exact ((Finset.mem_sdiff.mp h).2 hf).elim
        · rintro rfl
          exact heD
      have hSub : (C \ D) ∪ (D \ C) ⊆ A := by
        intro f hf
        rcases Finset.mem_union.mp hf with h | h
        · exact hCA (Finset.mem_sdiff.mp h).1
        · exact hDA (Finset.mem_sdiff.mp h).1
      refine ⟨(C \ D) ∪ (D \ C), hSub, G.evenOn_symmetricDifference hC hD, ?_⟩
      intro f hf
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, only f hf, hCmarks f hf]
      by_cases h : f = e
      · subst f
        simp [he]
      · simp [h]
  obtain ⟨C,hCA,hC,hL⟩ := core L Finset.Subset.rfl
  exact ⟨C,hCA,hC,fun e he => (hL e he).mpr he⟩

/-- An odd cut consisting only of marked edges prevents any even support
from containing every mark. -/
theorem no_evenOn_containing_of_odd_cut {A L : Finset E} (X : Finset V)
    (hCut : G.boundaryOn A X ⊆ L) (hOdd : Odd (G.boundaryOn A X).card) :
    ¬ ∃ C ⊆ A, G.EvenOn C ∧ L ⊆ C := by
  rintro ⟨C,hCA,hC,hLC⟩
  have hEq : G.boundaryOn C X = G.boundaryOn A X := by
    refine Finset.Subset.antisymm (G.boundaryOn_mono hCA X) ?_
    intro e he
    exact G.mem_boundaryOn.mpr ⟨hLC (hCut he),(G.mem_boundaryOn.mp he).2⟩
  have hEven := G.even_boundaryOn_of_even_support C X hC
  rw [hEq] at hEven
  exact (Nat.not_even_iff_odd.mpr hOdd) hEven

end Flow8.SignedGraph
