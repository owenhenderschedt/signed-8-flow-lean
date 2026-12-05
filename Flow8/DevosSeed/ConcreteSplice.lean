import Flow8.DevosSeed.ConcretePath

/-! Concrete multigraph path concatenation, reversal and splitting. No
parallel edges are identified, including in the resulting circuit. -/

namespace Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} {ends : E → Bool → V}

theorem mem_vertices_append {u v w : V} (p : Walk ends u v) (q : Walk ends v w) (x : V) :
    x ∈ (p.append q).vertices ↔ x ∈ p.vertices ∨ x ∈ q.vertices := by
  induction p with
  | nil v =>
    simp only [Walk.append, Walk.vertices, List.mem_singleton]
    exact ⟨Or.inr, fun h => h.elim (fun h => h.symm ▸ q.start_mem_vertices) id⟩
  | cons e b t ih => simp [Walk.append,Walk.vertices,ih,or_assoc]

theorem vertices_nonempty {u v : V} (p : Walk ends u v) : p.vertices ≠ [] := by
  cases p <;> simp [Walk.vertices]

/-- Vertex simplicity already implies that no concrete edge repeats. -/
theorem edges_nodup_of_vertices_nodup {u v : V} (p : Walk ends u v)
    (h : p.vertices.Nodup) : p.edges.Nodup := by
  induction p with
  | nil => simp [Walk.edges]
  | cons e b t ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun he => hn (t.end_mem_vertices_of_edge he b),ih ht⟩

theorem append_vertices_nodup {u v w : V} (p : Walk ends u v) (q : Walk ends v w)
    (hp : p.vertices.Nodup) (hq : q.vertices.Nodup)
    (h : ∀ x ∈ p.vertices, x ∈ q.vertices → x = v) :
    (p.append q).vertices.Nodup := by
  induction p with
  | nil => exact hq
  | cons e b t ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hp
    refine List.nodup_cons.mpr ⟨?_,ih q ht hq (fun x h₀ h₁ => h x (List.mem_cons_of_mem _ h₀) h₁)⟩
    intro hm
    rcases (mem_vertices_append t q _).mp hm with hm|hm
    · exact hn hm
    · have heq := h (ends e b) List.mem_cons_self hm
      exact hn (heq.symm ▸ t.end_mem_vertices)

private def singletonStep (e : E) (b : Bool) :
    Walk ends (ends e b) (ends e (!b)) := .cons e b (.nil _)

private theorem vertices_append_singletonStep {u v w : V} (e : E) (b : Bool)
    (p : Walk ends u v) (hv : ends e b = v) (hw : ends e (!b) = w) :
    (p.append ((singletonStep e b).cast hv hw)).vertices = p.vertices ++ [w] := by
  induction p with
  | nil => simp [Walk.append,Walk.vertices,singletonStep,hv,hw]
  | cons e b t ih => simp [Walk.append,Walk.vertices,ih]

def reverse {u v : V} (p : Walk ends u v) : Walk ends v u :=
  match p with
  | .nil _ => .nil _
  | .cons e b t => (reverse t).append
      ((singletonStep e (!b)).cast rfl (by simp))

@[simp] theorem edges_reverse {u v : V} (p : Walk ends u v) :
    p.reverse.edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons e b t ih =>
    simp [Walk.reverse,Walk.edges,singletonStep,ih]

@[simp] theorem vertices_reverse {u v : V} (p : Walk ends u v) :
    p.reverse.vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | cons e b t ih =>
    simp [Walk.reverse,vertices_append_singletonStep,Walk.vertices,ih]

/-- Split a concrete path at a displayed vertex. Equality of walks is
retained so that edge sets and vertex orders can be read from the split. -/
theorem exists_splitAt {u v x : V} (p : Walk ends u v) (hx : x ∈ p.vertices) :
    ∃ (l : Walk ends u x) (r : Walk ends x v), p = l.append r := by
  induction p with
  | nil u =>
    obtain rfl : x = u := by simpa [Walk.vertices] using hx
    exact ⟨.nil _, .nil _, rfl⟩
  | cons e b t ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨.nil _, .cons e b t, rfl⟩
    · obtain ⟨l,r,he⟩ := ih hx
      exact ⟨.cons e b l, r, congrArg (Walk.cons e b) he⟩

theorem append_left_vertices_nodup {u v w : V} (p : Walk ends u v) (q : Walk ends v w)
    (h : (p.append q).vertices.Nodup) : p.vertices.Nodup := by
  induction p with
  | nil => simp [Walk.vertices]
  | cons e b t ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun he => hn ((mem_vertices_append t q _).mpr (Or.inl he)),ih q ht⟩

theorem append_right_vertices_nodup {u v w : V} (p : Walk ends u v) (q : Walk ends v w)
    (h : (p.append q).vertices.Nodup) : q.vertices.Nodup := by
  induction p with
  | nil => exact h
  | cons e b t ih => exact ih q (List.nodup_cons.mp h).2

theorem append_common_eq_of_nodup {u v w : V} (p : Walk ends u v) (q : Walk ends v w)
    (h : (p.append q).vertices.Nodup) (x : V) (hx : x ∈ p.vertices) (hxq : x ∈ q.vertices) :
    x = v := by
  induction p with
  | nil u => simpa [Walk.vertices] using hx
  | cons e b t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (hn ((mem_vertices_append t q _).mpr (Or.inr hxq))).elim
    · exact ih q ht hx hxq

end Flow8.Remaining.Data.Walk
