import Flow8.DevosSeed.CircleInsertion
import Flow8.DevosSeed.EdgeSubdivisionConnectivity

/-! Lift a circular boundary across a concrete signed edge subdivision.
A subdivision on the boundary inserts an isolated off-boundary slot;
a subdivision outside it preserves the original cyclic enumeration. -/
namespace Flow8.SignedGraph.EdgeSubdivision

open Flow8.DevosSeed.CircleInterval
open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

variable {V E W J : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq J]
variable {G : SignedGraph V E} {H : SignedGraph W J} (S : G.EdgeSubdivision H)

def offFrame (B : CircularFrame G) (i : Fin B.n) :
    (G.underlyingOn {e | e ∉ B.edgeSupport}).ConnectedComponent :=
  (G.underlyingOn {e | e ∉ B.edgeSupport}).connectedComponentMk (B.v i)

abbrev FrameLiftIndex (B : CircularFrame G) (B' : CircularFrame H) :=
  Fin B.n ↪o Fin B'.n

structure FrameLift (B : CircularFrame G) where
  frame : CircularFrame H
  index : FrameLiftIndex B frame
  vertex_eq : ∀ i, frame.v (index i) = S.vert (B.v i)
  edgeSupport_eq : frame.edgeSupport =
    if S.cut ∈ B.edgeSupport then insert S.extra (B.edgeSupport.map S.edge)
    else B.edgeSupport.map S.edge
  vertexSupport_eq : frame.vertexSupport =
    if S.cut ∈ B.edgeSupport then insert S.mid (B.vertexSupport.map S.vert)
    else B.vertexSupport.map S.vert
  nonInterlacing : NonInterlacing (offFrame B) → NonInterlacing (offFrame frame)
  nonInterlacingOn : ∀ A : Set E, (S.cut ∈ B.edgeSupport → S.cut ∉ A) →
    NonInterlacing (fun i => (G.underlyingOn A).connectedComponentMk (B.v i)) →
      NonInterlacing (fun i => (H.underlyingOn (S.mapAllowed A)).connectedComponentMk (frame.v i))

private theorem allowed_offFrame (B : CircularFrame G) (C : CircularFrame H)
    (hC : C.edgeSupport = if S.cut ∈ B.edgeSupport then
      insert S.extra (B.edgeSupport.map S.edge) else B.edgeSupport.map S.edge) :
    {d | d ∉ C.edgeSupport} = S.mapAllowed {e | e ∉ B.edgeSupport} := by
  classical
  ext e
  rcases S.edge_cover e with rfl|⟨f,rfl⟩
  · change (S.extra ∉ C.edgeSupport) ↔ S.extra ∈ S.mapAllowed {e | e ∉ B.edgeSupport}
    have hne : S.extra ∉ B.edgeSupport.map S.edge := by
      rintro hm
      obtain ⟨f,_,hf⟩ := Finset.mem_map.mp hm
      exact S.extra_fresh f hf
    rw [S.mapAllowed_extra,hC]
    by_cases h : S.cut ∈ B.edgeSupport <;> simp [h,hne]
  · change (S.edge f ∉ C.edgeSupport) ↔ S.edge f ∈ S.mapAllowed {e | e ∉ B.edgeSupport}
    rw [S.mapAllowed_edge,hC]
    by_cases h : S.cut ∈ B.edgeSupport <;> simp [h,S.extra_fresh]

private theorem offFrame_eq_old (B : CircularFrame G) (C : CircularFrame H)
    (hC : {d | d ∉ C.edgeSupport} = S.mapAllowed {e | e ∉ B.edgeSupport})
    {i j : Fin B.n} {k l : Fin C.n}
    (hi : C.v k = S.vert (B.v i)) (hj : C.v l = S.vert (B.v j)) :
    offFrame C k = offFrame C l ↔ offFrame B i = offFrame B j := by
  simp only [offFrame,SimpleGraph.ConnectedComponent.eq,hC,hi,hj]
  exact S.reachable_mapAllowed_iff _ _ _

private theorem step_old {f : E} (hF : f ≠ S.cut) {u v : V} (b : Bool)
    (hu : G.vertex f b = u) (hv : G.vertex f (!b) = v) :
    ∃ d : Bool, H.vertex (S.edge f) d = S.vert u ∧
      H.vertex (S.edge f) (!d) = S.vert v := by
  classical
  refine ⟨b,?_,?_⟩ <;> rw [S.old_end, if_neg]
  · exact congrArg S.vert hu
  · exact fun h => hF h.1
  · exact congrArg S.vert hv
  · exact fun h => hF h.1

private theorem split_steps {u v : V} (b : Bool)
    (hu : G.vertex S.cut b = u) (hv : G.vertex S.cut (!b) = v) :
    ∃ f g : J, ((f = S.edge S.cut ∧ g = S.extra) ∨ (f = S.extra ∧ g = S.edge S.cut)) ∧
      (∃ d : Bool, H.vertex f d = S.vert u ∧ H.vertex f (!d) = S.mid) ∧
      (∃ d : Bool, H.vertex g d = S.mid ∧ H.vertex g (!d) = S.vert v) := by
  classical
  have hMid : H.vertex (S.edge S.cut) S.side = S.mid := by simp [S.old_end]
  have hKeep : H.vertex (S.edge S.cut) (!S.side) = S.vert (G.vertex S.cut (!S.side)) := by
    have hn : (!S.side) ≠ S.side := by cases hz : S.side <;> decide
    rw [S.old_end,if_neg (fun h => hn h.2)]
  by_cases hb : b = S.side
  · subst b
    exact ⟨S.extra,S.edge S.cut,Or.inr ⟨rfl,rfl⟩,
      ⟨S.extraSide,S.extra_end_old.trans (congrArg S.vert hu),S.extra_end_mid⟩,
      ⟨S.side,hMid,hKeep.trans (congrArg S.vert hv)⟩⟩
  · have hb' : b = !S.side := by cases hz : S.side <;> cases b <;> simp_all
    rw [hb'] at hu hv
    rw [Bool.not_not] at hv
    refine ⟨S.edge S.cut,S.extra,Or.inl ⟨rfl,rfl⟩,
      ⟨!S.side,hKeep.trans (congrArg S.vert hu),?_⟩,
      ⟨!S.extraSide,S.extra_end_mid,?_⟩⟩
    · rw [Bool.not_not]; exact hMid
    · rw [Bool.not_not]; exact S.extra_end_old.trans (congrArg S.vert hv)

private theorem insertNth_injective {n : ℕ} {T : Type*} (r : Fin (n+1)) (a : T)
    (f : Fin n → T) (hf : Function.Injective f) (hFresh : ∀ i, f i ≠ a) :
    Function.Injective (Fin.insertNth r a f) := by
  intro x y h
  by_cases hx : x = r
  · subst x
    by_contra hy
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hy)
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
    exact hFresh j h.symm
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hx
    by_cases hy : y = r
    · subst y
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
      exact (hFresh i h).elim
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hy
      simp only [Fin.insertNth_apply_succAbove] at h
      exact congrArg r.succAbove (hf h)

private theorem lift_frame_outside (B : CircularFrame G) (hb : S.cut ∉ B.edgeSupport) :
    Nonempty (S.FrameLift B) := by
  classical
  let C : CircularFrame H := {
    n := B.n
    count := B.count
    v := S.vert ∘ B.v
    e := S.edge ∘ B.e
    inj_v := S.vert.injective.comp B.inj_v
    inj_e := S.edge.injective.comp B.inj_e
    step := by
      intro i
      obtain ⟨d,hv,hw⟩ := B.step i
      exact S.step_old (fun h => hb (h ▸ B.edge_mem i)) d hv hw }
  have hCe : C.edgeSupport = B.edgeSupport.map S.edge := by
    ext e
    simp only [CircularFrame.edgeSupport,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_map,C,Function.comp_apply]
    exact ⟨fun ⟨i,hi⟩ => ⟨B.e i,⟨i,rfl⟩,hi⟩,fun ⟨_,⟨i,rfl⟩,hi⟩ => ⟨i,hi⟩⟩
  have hCv : C.vertexSupport = B.vertexSupport.map S.vert := by
    ext v
    simp only [CircularFrame.vertexSupport,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_map,C,Function.comp_apply]
    exact ⟨fun ⟨i,hi⟩ => ⟨B.v i,⟨i,rfl⟩,hi⟩,fun ⟨_,⟨i,rfl⟩,hi⟩ => ⟨i,hi⟩⟩
  have hCe' : C.edgeSupport =
      if S.cut ∈ B.edgeSupport then insert S.extra (B.edgeSupport.map S.edge)
      else B.edgeSupport.map S.edge := by rw [if_neg hb]; exact hCe
  refine ⟨⟨C,OrderEmbedding.ofStrictMono id strictMono_id,fun _ => rfl,hCe',?_,?_,?_⟩⟩
  · rw [if_neg hb]; exact hCv
  · intro hN
    exact hN.congr_labels (fun i j => S.offFrame_eq_old B C (S.allowed_offFrame B C hCe') rfl rfl)
  · intro A _ hN
    apply hN.congr_labels
    intro i j
    simp only [C,Function.comp_apply,SimpleGraph.ConnectedComponent.eq]
    exact S.reachable_mapAllowed_iff A _ _

private theorem lift_frame_on (B : CircularFrame G) (j : Fin B.n) (hJ : B.e j = S.cut) :
    Nonempty (S.FrameLift B) := by
  classical
  let r := insertedAfter j
  have hb : S.cut ∈ B.edgeSupport := hJ ▸ B.edge_mem j
  obtain ⟨d,hd₀,hd₁⟩ := B.step j
  rw [hJ] at hd₀ hd₁
  obtain ⟨f,g,hPair,hF,hG⟩ := S.split_steps d hd₀ hd₁
  let e0 (i : Fin B.n) := if i = j then f else S.edge (B.e i)
  let ev : Fin (B.n+1) → W := Fin.insertNth (α := fun _ => W) r S.mid (fun i => S.vert (B.v i))
  let ee : Fin (B.n+1) → J := Fin.insertNth (α := fun _ => J) r g e0
  have hCut (i : Fin B.n) (hi : i ≠ j) : B.e i ≠ S.cut :=
    fun h => hi (B.inj_e (h.trans hJ.symm))
  have hAvoidF (i : Fin B.n) (hi : i ≠ j) : S.edge (B.e i) ≠ f := by
    rcases hPair with ⟨h,_⟩|⟨h,_⟩
    · rw [h]; exact S.edge.injective.ne (hCut i hi)
    · rw [h]; exact S.extra_fresh _
  have hAvoidG (i : Fin B.n) (hi : i ≠ j) : S.edge (B.e i) ≠ g := by
    rcases hPair with ⟨_,h⟩|⟨_,h⟩
    · rw [h]; exact S.extra_fresh _
    · rw [h]; exact S.edge.injective.ne (hCut i hi)
  have hFg : f ≠ g := by
    rcases hPair with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h']
    · exact S.extra_fresh _
    · exact (S.extra_fresh _).symm
  have hInj : Function.Injective e0 := by
    intro a b eq
    by_cases ha : a = j <;> by_cases hn : b = j
    · exact ha.trans hn.symm
    · exact (hAvoidF b hn ((if_neg hn).symm.trans (eq.symm.trans (if_pos ha)))).elim
    · exact (hAvoidF a ha ((if_neg ha).symm.trans (eq.trans (if_pos hn)))).elim
    · exact B.inj_e (S.edge.injective ((if_neg ha).symm.trans (eq.trans (if_neg hn))))
  have hFresh (i : Fin B.n) : e0 i ≠ g := by
    by_cases h : i = j
    · rw [show e0 i = f from if_pos h]; exact hFg
    · rw [show e0 i = S.edge (B.e i) from if_neg h]; exact hAvoidG i h
  let C : CircularFrame H := {
    n := B.n+1
    count := by omega
    v := ev
    e := ee
    inj_v := insertNth_injective r S.mid _ (S.vert.injective.comp B.inj_v) (fun i => S.mid_fresh _)
    inj_e := insertNth_injective r g e0 hInj hFresh
    step := by
      intro k
      by_cases hk : k = r
      · subst k
        have hNext : next r = r.succAbove (next j) := next_of_inserted j
        simp only [ev,ee,Fin.insertNth_apply_same,hNext,Fin.insertNth_apply_succAbove]
        exact hG
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hk
      by_cases hi : i = j
      · subst i
        have hNext : next (r.succAbove j) = r := next_before_inserted j
        simp only [ev,ee,Fin.insertNth_apply_succAbove,hNext,Fin.insertNth_apply_same,
          e0,if_pos rfl,if_true]
        exact hF
      · obtain ⟨b,h₀,h₁⟩ := B.step i
        have hNext : next (r.succAbove i) = r.succAbove (next i) := next_old_of_ne_inserted j i hi
        simp only [ev,ee,Fin.insertNth_apply_succAbove,hNext,e0,if_neg hi]
        exact S.step_old (hCut i hi) b h₀ h₁ }
  have hVertex (i : Fin B.n) : C.v (r.succAbove i) = S.vert (B.v i) := by
    change ev (r.succAbove i) = _
    simp [ev]
  have hMiddle : C.v r = S.mid := by
    change ev r = _
    simp [ev]
  have hEdge (i : Fin B.n) : C.e (r.succAbove i) = e0 i := by
    change ee (r.succAbove i) = _
    simp [ee]
  have hAt : C.e r = g := by
    change ee r = _
    simp [ee]
  have hCv : C.vertexSupport = insert S.mid (B.vertexSupport.map S.vert) := by
    ext v
    simp only [CircularFrame.vertexSupport,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_map]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi : i = r
      · exact Or.inl (hi.symm ▸ hMiddle)
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
        exact Or.inr ⟨B.v k,⟨k,rfl⟩,(hVertex k).symm⟩
    · rintro (rfl|⟨_,⟨i,rfl⟩,hi⟩)
      · exact ⟨r,hMiddle⟩
      · exact ⟨r.succAbove i,(hVertex i).trans hi⟩
  have hCe : C.edgeSupport = insert S.extra (B.edgeSupport.map S.edge) := by
    have hAtF : C.e (r.succAbove j) = f := (hEdge j).trans (if_pos rfl)
    ext e
    simp only [CircularFrame.edgeSupport,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_map]
    constructor
    · rintro ⟨i,rfl⟩
      have gMem : g = S.extra ∨ ∃ d : E, (∃ i, B.e i = d) ∧ S.edge d = g := by
        rcases hPair with ⟨_,h⟩|⟨_,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨S.cut,⟨j,hJ⟩,h.symm⟩
      have fMem : f = S.extra ∨ ∃ d : E, (∃ i, B.e i = d) ∧ S.edge d = f := by
        rcases hPair with ⟨h,_⟩|⟨h,_⟩
        · exact Or.inr ⟨S.cut,⟨j,hJ⟩,h.symm⟩
        · exact Or.inl h
      by_cases hi : i = r
      · subst i; rw [hAt]; exact gMem
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
        by_cases hk : k = j
        · subst k; rw [hAtF]; exact fMem
        · rw [hEdge,show e0 k = S.edge (B.e k) from if_neg hk]
          exact Or.inr ⟨B.e k,⟨k,rfl⟩,rfl⟩
    · rintro (rfl|⟨_,⟨i,rfl⟩,he⟩)
      · rcases hPair with ⟨_,h⟩|⟨h,_⟩
        · exact ⟨r,hAt.trans h⟩
        · exact ⟨r.succAbove j,hAtF.trans h⟩
      · by_cases hi : i = j
        · subst i
          rw [hJ] at he
          rcases hPair with ⟨h,_⟩|⟨_,h⟩
          · exact ⟨r.succAbove j,hAtF.trans (h.trans he)⟩
          · exact ⟨r,hAt.trans (h.trans he)⟩
        · exact ⟨r.succAbove i,(hEdge i).trans ((if_neg hi).trans he)⟩
  have hCe' : C.edgeSupport = if S.cut ∈ B.edgeSupport then
      insert S.extra (B.edgeSupport.map S.edge) else B.edgeSupport.map S.edge := by rw [if_pos hb]; exact hCe
  have hAllowed := S.allowed_offFrame B C hCe'
  refine ⟨⟨C,OrderEmbedding.ofStrictMono r.succAbove (Fin.strictMono_succAbove r),
    hVertex,hCe',?_,?_,?_⟩⟩
  · rw [if_pos hb]; exact hCv
  · intro hN
    apply hN.insert_isolated r (fun i j => S.offFrame_eq_old B C hAllowed (hVertex i) (hVertex j))
    intro i h
    have hR := SimpleGraph.ConnectedComponent.exact h
    change (H.underlyingOn {e | e ∉ C.edgeSupport}).Reachable (C.v r) (C.v (r.succAbove i)) at hR
    rw [hAllowed,hMiddle,hVertex] at hR
    exact S.middle_not_reachable_of_missing {e | e ∉ B.edgeSupport} (fun he => he hb) _ hR
  · intro A hCutA hN
    apply hN.insert_isolated r
    · intro i j
      simp only [hVertex,SimpleGraph.ConnectedComponent.eq]
      exact S.reachable_mapAllowed_iff A _ _
    · intro i h
      have hR := SimpleGraph.ConnectedComponent.exact h
      rw [hMiddle,hVertex] at hR
      exact S.middle_not_reachable_of_missing A (hCutA hb) _ hR

theorem exists_lift_frame (B : CircularFrame G) : Nonempty (S.FrameLift B) := by
  classical
  by_cases h : S.cut ∈ B.edgeSupport
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact S.lift_frame_on B j hj
  · exact S.lift_frame_outside B h

noncomputable def lift_frame (B : CircularFrame G) : S.FrameLift B :=
  Classical.choice (S.exists_lift_frame B)

end Flow8.SignedGraph.EdgeSubdivision
