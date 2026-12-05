import Flow8.Basic

namespace Flow8.SignedGraph

variable {V E I : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

lemma net_congr_at (x y : E → ℤ) (v : V)
    (h : ∀ e k, G.vertex e k = v → x e = y e) : G.net x v = G.net y v := by
  unfold net
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  · split <;> simp_all [contrib]
  · split <;> simp_all [contrib]

/-- The gluing statement uses a common bidirection, so it asks for equality of
edge values, not equality of the signed contributions at the two ends. -/
theorem glue_partition (owner : V → I) (k : ℕ) (localValues : I → E → ℤ)
    (hLocal : ∀ i, G.LocalFlow {v | owner v = i} k (localValues i))
    (hAgree : ∀ e, localValues (owner (G.vertex e false)) e =
      localValues (owner (G.vertex e true)) e) : G.HasFlow k := by
  let x : E → ℤ := fun e => localValues (owner (G.vertex e false)) e
  refine ⟨x, ?_, ?_⟩
  · intro v
    rw [G.net_congr_at x (localValues (owner v)) v]
    · exact (hLocal (owner v)).1 v rfl
    · intro e h he
      cases h
      · exact congrArg (fun w => localValues (owner w) e) he
      · exact (hAgree e).trans (congrArg (fun w => localValues (owner w) e) he)
  · intro e
    exact (hLocal (owner (G.vertex e false))).2 e ⟨false, rfl⟩

end Flow8.SignedGraph
