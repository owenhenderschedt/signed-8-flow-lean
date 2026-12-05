import Flow8.DevosSeed.EdgeSubdivision

/-! Subdividing a selected edge preserves the connectivity relation
between all the original vertices. If the selected edge is absent,
the new vertex is isolated in the selected support. -/
namespace Flow8.SignedGraph.EdgeSubdivision

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V E W J : Type*} [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq V] [DecidableEq W]
variable {G : SignedGraph V E} {H : SignedGraph W J} (S : G.EdgeSubdivision H)

def mapAllowed (A : Set E) : Set J :=
  S.edge '' A ∪ {e | e = S.extra ∧ S.cut ∈ A}

@[simp] theorem mapAllowed_edge (A : Set E) (e : E) :
    S.edge e ∈ S.mapAllowed A ↔ e ∈ A := by
  constructor
  · rintro (⟨f,hf,he⟩|⟨he,_⟩)
    · exact (S.edge.injective he) ▸ hf
    · exact (S.extra_fresh _ he).elim
  · exact fun he => Or.inl ⟨e,he,rfl⟩

@[simp] theorem mapAllowed_extra (A : Set E) : S.extra ∈ S.mapAllowed A ↔ S.cut ∈ A := by
  constructor
  · rintro (⟨f,_,he⟩|⟨_,he⟩)
    · exact (S.extra_fresh _ he).elim
    · exact he
  · exact fun he => Or.inr ⟨rfl,he⟩

private theorem reach_incidence {X D : Type*} (K : SignedGraph X D)
    (A : Set D) (e : D) (he : e ∈ A) (b : Bool) :
    (K.underlyingOn A).Reachable (K.vertex e b) (K.vertex e (!b)) := by
  by_cases hn : K.vertex e b = K.vertex e (!b)
  · rw [hn]
  · exact SimpleGraph.Adj.reachable ⟨hn,e,he,b,rfl,rfl⟩

theorem reachable_step_mapAllowed (A : Set E) (e : E) (he : e ∈ A) (b : Bool) :
    (H.underlyingOn (S.mapAllowed A)).Reachable
      (S.vert (G.vertex e b)) (S.vert (G.vertex e (!b))) := by
  classical
  by_cases hc : e = S.cut
  · subst e
    have hMid : H.vertex (S.edge S.cut) S.side = S.mid := by simp [S.old_end]
    have hStart : H.vertex (S.edge S.cut) (!S.side) = S.vert (G.vertex S.cut (!S.side)) := by
      have hb' : (!S.side) ≠ S.side := by cases ht : S.side <;> decide
      rw [S.old_end,if_neg (fun h => hb' h.2)]
    have hN := reach_incidence H (S.mapAllowed A) (S.edge S.cut) ((S.mapAllowed_edge _ _).mpr he) S.side
    rw [hMid,hStart] at hN
    have hE := reach_incidence H (S.mapAllowed A) S.extra ((S.mapAllowed_extra _).mpr he) S.extraSide
    rw [S.extra_end_old,S.extra_end_mid] at hE
    by_cases hb : b = S.side
    · rw [hb]
      exact hE.trans hN
    · have hb' : b = !S.side := by cases hS : S.side <;> cases b <;> simp_all
      rw [hb',Bool.not_not]
      exact (hE.trans hN).symm
  · have hNow (d : Bool) : H.vertex (S.edge e) d = S.vert (G.vertex e d) := by
      rw [S.old_end,if_neg (fun h => hc h.1)]
    have h := reach_incidence H (S.mapAllowed A) (S.edge e) ((S.mapAllowed_edge _ _).mpr he) b
    rwa [hNow,hNow] at h

theorem reachable_mapAllowed_of_old (A : Set E) {u v : V}
    (h : (G.underlyingOn A).Reachable u v) :
    (H.underlyingOn (S.mapAllowed A)).Reachable (S.vert u) (S.vert v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons hadj _ ih =>
    obtain ⟨_,e,he,b,hu,hv⟩ := hadj
    have hStep := S.reachable_step_mapAllowed A e he b
    rw [hu,hv] at hStep
    exact hStep.trans ih

noncomputable def retract (w : W) : V := by
  classical
  exact if h : ∃ v, S.vert v = w then Classical.choose h else G.vertex S.cut S.side

@[simp] theorem retract_orig (v : V) : S.retract (S.vert v) = v := by
  classical
  let hv : ∃ x : V, S.vert x = S.vert v := ⟨v,rfl⟩
  unfold retract
  rw [dif_pos hv]
  exact S.vert.injective (Classical.choose_spec hv)

@[simp] theorem retract_mid : S.retract S.mid = G.vertex S.cut S.side := by
  classical
  refine dif_neg ?_
  rintro ⟨v,hv⟩
  exact S.mid_fresh v hv

@[simp] theorem retract_edge_end (e : E) (b : Bool) :
    S.retract (H.vertex (S.edge e) b) = G.vertex e b := by
  classical
  rw [S.old_end]
  split
  · rename_i h
    rw [S.retract_mid,h.1,h.2]
  · exact S.retract_orig _

theorem retract_extra_end (b : Bool) :
    S.retract (H.vertex S.extra b) = G.vertex S.cut S.side := by
  by_cases hb : b = S.extraSide
  · rw [hb,S.extra_end_old,S.retract_orig]
  · have hb' : b = !S.extraSide := by cases hb₀ : S.extraSide <;> cases b <;> simp_all
    rw [hb',S.extra_end_mid,S.retract_mid]

theorem reachable_old_of_mapAllowed (A : Set E) {u v : W}
    (h : (H.underlyingOn (S.mapAllowed A)).Reachable u v) :
    (G.underlyingOn A).Reachable (S.retract u) (S.retract v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons hadj _ ih =>
    obtain ⟨_,e,he,b,hu,hv⟩ := hadj
    apply SimpleGraph.Reachable.trans _ ih
    rw [← hu,← hv]
    rcases S.edge_cover e with rfl|⟨d,rfl⟩
    · rw [S.retract_extra_end,S.retract_extra_end]
    · rw [S.retract_edge_end,S.retract_edge_end]
      exact reach_incidence G A d ((S.mapAllowed_edge _ _).mp he) b

theorem reachable_mapAllowed_iff (A : Set E) (u v : V) :
    (H.underlyingOn (S.mapAllowed A)).Reachable (S.vert u) (S.vert v) ↔
      (G.underlyingOn A).Reachable u v := by
  exact ⟨fun h => by simpa only [S.retract_orig] using S.reachable_old_of_mapAllowed A h,
    S.reachable_mapAllowed_of_old A⟩

theorem middle_no_adj_if_missing (A : Set E) (hc : S.cut ∉ A) (w : W) :
    ¬ (H.underlyingOn (S.mapAllowed A)).Adj S.mid w := by
  classical
  rintro ⟨_,e,he,b,hm,_⟩
  rcases S.edge_cover e with rfl|⟨f,rfl⟩
  · exact hc ((S.mapAllowed_extra _).mp he)
  · have hf := (S.mapAllowed_edge _ _).mp he
    have hNo : ¬ (f = S.cut ∧ b = S.side) := fun h => hc (h.1 ▸ hf)
    rw [S.old_end,if_neg hNo] at hm
    exact S.mid_fresh _ hm

theorem middle_not_reachable_of_missing (A : Set E) (hc : S.cut ∉ A) (v : V) :
    ¬ (H.underlyingOn (S.mapAllowed A)).Reachable S.mid (S.vert v) := by
  rintro ⟨p⟩
  generalize hx : S.mid = x at p
  generalize hy : S.vert v = y at p
  cases p with
  | nil => exact S.mid_fresh v (hy.trans hx.symm)
  | cons hadj _ => exact S.middle_no_adj_if_missing A hc _ (hx.symm ▸ hadj)

end Flow8.SignedGraph.EdgeSubdivision
