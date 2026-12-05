import Flow8.DevosSeed.STFaceWalkTimes

/-! A geometrically parametrized simple closed walk traces its points only once. -/

namespace Flow8.DevosSeed.ST

open Set GraphMinor.Surface GraphMinor.GM11

variable {X : Type*} [TopologicalSpace X] {D : Drawing X} {φ : ℝ → X}

lemma drawing_edges_eq_of_common {e f : Set X} {p : X}
    (he : e ∈ D.E) (hf : f ∈ D.E) (hp : p ∈ e) (hq : p ∈ f) : e = f := by
  have hconn : IsPathConnected (e ∪ f) :=
    he.2.2.1.union hf.2.2.1 ⟨p,hp,hq⟩
  have hsub : e ∪ f ⊆ D.U \ D.V := Set.union_subset he.2.1 hf.2.1
  exact (he.2.2.2 _ hsub hconn Set.subset_union_left).symm.trans
    (hf.2.2.2 _ hsub hconn Set.subset_union_right)

private lemma support_ne_nil {u v : X} (W : GraphWalk D.toGraph u v) :
    W.support ≠ [] := by cases W <;> simp [GraphWalk.support]

private lemma classify {a b : ℝ} {u v : X} (W : GraphWalk D.toGraph u v)
    (h : RunsAlongOn D φ a b W) {t : ℝ} (ht : t ∈ Ico a b) :
    (φ t ∈ D.V ∧ φ t ∈ W.support.dropLast) ∨
      ∃ e ∈ W.edges, e ∈ D.E ∧ φ t ∈ e := by
  induction W generalizing a with
  | nil hV =>
    obtain ⟨rfl,_⟩ := h
    exact (not_lt_of_ge ht.1 ht.2).elim
  | @cons x y z e hEdge tail ih =>
    obtain ⟨c,hac,hφ,_,hImage,hTail⟩ := h
    have hL : (GraphWalk.cons hEdge tail).support.dropLast = x :: tail.support.dropLast :=
      List.dropLast_cons_of_ne_nil (support_ne_nil tail)
    by_cases htc : c ≤ t
    · rcases ih hTail ⟨htc,ht.2⟩ with hv | ⟨f,hf,hE,hpf⟩
      · rw [hL]
        exact Or.inl ⟨hv.1,List.mem_cons_of_mem _ hv.2⟩
      · exact Or.inr ⟨f,List.mem_cons_of_mem _ hf,hE,hpf⟩
    by_cases ha : a = t
    · rw [hL]
      exact Or.inl ⟨ha ▸ hφ.symm ▸ hEdge.2.1,
        List.mem_cons.mpr (Or.inl (ha ▸ hφ))⟩
    have hp : φ t ∈ e := hImage ▸ Set.mem_image_of_mem φ
      ⟨lt_of_le_of_ne ht.1 ha,lt_of_not_ge htc⟩
    exact Or.inr ⟨e,List.mem_cons_self,hEdge.1,hp⟩

/-- Excluding the last endpoint eliminates the prescribed repeat of the starting point. -/
theorem runsAlong_injOn_Ico {a b : ℝ} {u v : X} (W : GraphWalk D.toGraph u v)
    (h : RunsAlongOn D φ a b W) (he : W.edges.Nodup) (hv : W.support.dropLast.Nodup) :
    InjOn φ (Ico a b) := by
  induction W generalizing a with
  | nil hV =>
    obtain ⟨rfl,_⟩ := h
    intro s hs
    exact (not_lt_of_ge hs.1 hs.2).elim
  | @cons x y z e hEdge tail ih =>
    obtain ⟨c,hac,hφ,hInj,hImage,hTail⟩ := h
    have hL : (GraphWalk.cons hEdge tail).support.dropLast = x :: tail.support.dropLast :=
      List.dropLast_cons_of_ne_nil (support_ne_nil tail)
    rw [hL,List.nodup_cons] at hv
    change (e :: tail.edges).Nodup at he
    rw [List.nodup_cons] at he
    have hInside {s : ℝ} (hs : s ∈ Ioo a c) : φ s ∈ e :=
      hImage ▸ Set.mem_image_of_mem φ hs
    have hDisj {s t : ℝ} (hs : s ∈ Ico a c) (ht : t ∈ Ico c b) :
        φ s ≠ φ t := by
      intro hEq
      rcases classify tail hTail ht with htv | ⟨f,hf,hEf,htf⟩
      · by_cases ha : a = s
        · exact hv.1 (by simpa only [← hEq,← ha,hφ] using htv.2)
        · exact (hEdge.1.2.1 (hInside ⟨lt_of_le_of_ne hs.1 ha,hs.2⟩)).2
            (hEq ▸ htv.1)
      · by_cases ha : a = s
        · exact (hEf.2.1 htf).2 (by simpa only [← hEq,← ha,hφ] using hEdge.2.1)
        · exact he.1 ((drawing_edges_eq_of_common hEdge.1 hEf
            (hInside ⟨lt_of_le_of_ne hs.1 ha,hs.2⟩) (hEq ▸ htf)).symm ▸ hf)
    intro s hs t ht hEq
    by_cases hsc : c ≤ s <;> by_cases htc : c ≤ t
    · exact ih hTail he.2 hv.2 ⟨hsc,hs.2⟩ ⟨htc,ht.2⟩ hEq
    · exact (hDisj ⟨ht.1,lt_of_not_ge htc⟩ ⟨hsc,hs.2⟩ hEq.symm).elim
    · exact (hDisj ⟨hs.1,lt_of_not_ge hsc⟩ ⟨htc,ht.2⟩ hEq).elim
    · by_cases hsa : a = s <;> by_cases hta : a = t
      · exact hsa.symm.trans hta
      · exact ((hEdge.1.2.1 (hInside ⟨lt_of_le_of_ne ht.1 hta,lt_of_not_ge htc⟩)).2
          (by simpa only [← hEq,← hsa,hφ] using hEdge.2.1)).elim
      · exact ((hEdge.1.2.1 (hInside ⟨lt_of_le_of_ne hs.1 hsa,lt_of_not_ge hsc⟩)).2
          (by simpa only [hEq,← hta,hφ] using hEdge.2.1)).elim
      · exact hInj ⟨lt_of_le_of_ne hs.1 hsa,lt_of_not_ge hsc⟩
          ⟨lt_of_le_of_ne ht.1 hta,lt_of_not_ge htc⟩ hEq

end Flow8.DevosSeed.ST
