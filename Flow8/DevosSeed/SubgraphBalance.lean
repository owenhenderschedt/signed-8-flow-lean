import Flow8.DevosSeed.Shrubbery

/-! Switching and signed-double-cover characterizations for an arbitrary
concrete edge selection, including the unbalanced circuit application. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [DecidableEq V] (G : SignedGraph V E)

lemma reachable_of_connectedOn {A : Finset E} {X : Finset V}
    (h : G.ConnectedOn A X) {v w : V} (hv : v ∈ X) (hw : w ∈ X) :
    (G.underlyingOn (↑A : Set E)).Reachable v w := by
  let f : ((G.underlyingOn (↑A : Set E)).induce (↑X : Set V)) →g
       (G.underlyingOn (↑A : Set E)) :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  exact (h.preconnected ⟨v,hv⟩ ⟨w,hw⟩).map f

/-- The signed-double-cover test applies to a connected concrete subgraph,
not only to the full ambient signed graph. -/
theorem opposite_lift_of_not_balancedOn [Fintype E] {A : Finset E} {X : Finset V}
    (hA : A ⊆ G.edgesInside A X) (hconn : G.ConnectedOn A X)
    (hn : ¬ G.BalancedOn A) (r : V) (hr : r ∈ X) :
    (G.signedCover (↑A : Set E)).Reachable (r,true) (r,false) := by
  classical
  let reach (v : V) (b : Bool) := (G.signedCover (↑A : Set E)).Reachable (r,true) (v,b)
  by_contra hfail
  have hreach (v : V) (hv : v ∈ X) : ∃ b, reach v b :=
    G.lifted_reachable _ (G.reachable_of_connectedOn hconn hr hv) true
  have huniq (v : V) : ¬ (reach v true ∧ reach v false) := by
    rintro ⟨h₀,h₁⟩
    exact hfail (h₁.trans (G.lifted_mirror (↑A : Set E) h₀).symm)
  let bit (v : V) : Bool := decide (reach v true)
  have hb (v : V) (hv : v ∈ X) : reach v (bit v) := by
    by_cases ht : reach v true
    · simpa [bit, ht] using ht
    · obtain ⟨b,hb⟩ := hreach v hv
      cases b
      · simpa [bit,ht] using hb
      · exact (ht hb).elim
  have hbool (v : V) (hv : v ∈ X) (i : Bool) (hi : reach v i) : i = bit v := by
    cases hi' : bit v <;> cases i <;> try rfl
    · exact (huniq v ⟨hi, hi' ▸ hb v hv⟩).elim
    · exact (huniq v ⟨hi' ▸ hb v hv, hi⟩).elim
  apply hn
  refine ⟨fun v => if bit v then 1 else -1, fun v => ?_, ?_⟩
  · cases bit v <;> simp
  · intro e he
    obtain ⟨_, h₀, h₁⟩ := G.mem_edgesInside.mp (hA he)
    obtain ⟨j, hj, hs⟩ := G.lifted_concrete_edge (↑A : Set E) e he false (bit (G.vertex e false))
    have heq : j = bit (G.vertex e true) := hbool _ h₁ _ ((hb _ h₀).trans hj)
    unfold compatible
    dsimp only
    simp only [Bool.not_false] at hs
    rw [← heq]
    omega

/-- Conversely, switching to a positive graph separates the two lifts.
The lifted vertex label times its switch sign is invariant along a walk. -/
theorem not_opposite_lift_of_balancedOn {A : Finset E} (hA : G.BalancedOn A) (v : V) :
    ¬ (G.signedCover (↑A : Set E)).Reachable (v,true) (v,false) := by
  rintro ⟨w⟩
  obtain ⟨s, hs, hp⟩ := hA
  let value (q : V × Bool) : ℤ := (if q.2 then 1 else -1) * s q.1
  have adj_eq : ∀ {u v : V × Bool}, (G.signedCover (↑A : Set E)).Adj u v → value u = value v := by
    rintro ⟨u,b⟩ ⟨v,c⟩ ⟨_,e,he,k,hu,hv,ht⟩
    have hx := hp e he
    unfold compatible at hx
    cases k <;> cases b <;> cases c <;> simp only [Bool.not_false, Bool.not_true, Prod.fst,
      Prod.snd, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul, Bool.true_eq] at * <;>
      rcases G.sign_eq e false with h₀ | h₀ <;> rcases G.sign_eq e true with h₁ | h₁ <;>
      simp_all [value] <;> omega
  have same {u v} (p : (G.signedCover (↑A : Set E)).Walk u v) : value u = value v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (adj_eq h).trans ih
  have h := same w
  rcases hs v with hv | hv <;> simp [value,hv] at h

end Flow8.SignedGraph
