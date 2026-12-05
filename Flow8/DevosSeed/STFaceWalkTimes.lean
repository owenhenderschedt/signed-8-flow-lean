import GraphMinor.GM11.Defs

/-! Exact vertex order of a certified facial walk. -/

namespace Flow8.DevosSeed.ST

open Set GraphMinor.Surface GraphMinor.GM11

variable {X : Type*} [TopologicalSpace X] {D : Drawing X} {φ : ℝ → X}

theorem of_runsAlong_support_time {a b : ℝ} {u v : X} (W : GraphWalk D.toGraph u v)
    (h : RunsAlongOn D φ a b W) (t : ℝ) (ht : t ∈ Icc a b) (hVertex : φ t ∈ D.V) :
    φ t ∈ W.support := by
  induction W generalizing a with
  | nil hV =>
    obtain ⟨hab,hφ⟩ := h
    have he : t = a := le_antisymm (hab.symm ▸ ht.2) ht.1
    simpa only [GraphWalk.support,List.mem_singleton,he] using hφ
  | @cons x y z e hEdge tail ih =>
    obtain ⟨c,hac,hφ,_,hImage,hTail⟩ := h
    by_cases htc : c ≤ t
    · exact List.mem_cons_of_mem _ (ih hTail ⟨htc,ht.2⟩)
    by_cases ha : a = t
    · exact List.mem_cons.mpr (Or.inl (ha ▸ hφ))
    have hp : φ t ∈ e := hImage ▸ Set.mem_image_of_mem φ ⟨lt_of_le_of_ne ht.1 ha,lt_of_not_ge htc⟩
    have he : e ∈ D.E := hEdge.1
    exact ((he.2.1 hp).2 hVertex).elim

/-- A facial walk's vertex times occur in strictly increasing order.
Every step comes with an open interval mapped to an open edge. -/
theorem runsAlong_times_of_support {a b : ℝ} {u v : X} (W : GraphWalk D.toGraph u v)
    (h : RunsAlongOn D φ a b W) :
    ∃ times : List ℝ, times.Pairwise (· < ·) ∧
      times.head? = some a ∧ times.getLast? = some b ∧ times.map φ = W.support := by
  induction W generalizing a with
  | nil hV =>
    obtain ⟨hab,hφ⟩ := h
    exact ⟨[a],by simp,by simp,by simp [hab],by simp [GraphWalk.support,hφ]⟩
  | @cons x y z e hEdge tail ih =>
    obtain ⟨c,hac,hφ,_,_,hTail⟩ := h
    obtain ⟨times,hP,hHead,hLast,hMap⟩ := ih hTail
    cases times with
    | nil => simp at hHead
    | cons d times =>
      have hdc : d = c := Option.some.inj hHead
      subst d
      have ht (j : ℝ) (hj : j ∈ c :: times) : a < j := by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hac
        · exact hac.trans ((List.pairwise_cons.mp hP).1 _ hj)
      exact ⟨a :: c :: times,List.pairwise_cons.mpr ⟨ht,hP⟩,rfl,
        by simpa using hLast,by simp [GraphWalk.support,hφ,hMap]⟩

end Flow8.DevosSeed.ST
