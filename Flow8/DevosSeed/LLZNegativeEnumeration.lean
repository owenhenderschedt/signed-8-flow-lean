import Flow8.DevosSeed.LLZPrecontractionInput

/-! Enumerate all and only the original negative edge IDs. This is
the exact finite input used to mark the terminal pairs. -/
namespace Flow8.SignedGraph

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem exists_negative_enumeration (A : Finset E) :
    ∃ F : Fin (G.negCount A) → ↥A, Function.Injective F ∧
      (∀ i, G.negative (F i).val) ∧
      ∀ e : ↥A, G.negative e.val → ∃ i, F i = e := by
  classical
  let N := A.filter G.negative
  have hCount : Fintype.card ↥N = G.negCount A := Fintype.card_coe _
  let p : Fin (G.negCount A) ≃ ↥N := (Fintype.equivFinOfCardEq hCount).symm
  let F (i : Fin (G.negCount A)) : ↥A :=
    ⟨(p i).val,(Finset.mem_filter.mp (p i).property).1⟩
  refine ⟨F,?_,fun i => (Finset.mem_filter.mp (p i).property).2,?_⟩
  · intro i j h
    exact p.injective (Subtype.ext (congrArg (fun d : ↥A => d.val) h))
  · intro e he
    let n : ↥N := ⟨e.val,Finset.mem_filter.mpr ⟨e.property,he⟩⟩
    obtain ⟨i,hi⟩ := p.surjective n
    exact ⟨i,Subtype.ext (congrArg (fun d : ↥N => d.val) hi)⟩

end Flow8.SignedGraph
