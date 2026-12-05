import Flow8.DevosSeed.SingletonFibreWalk
import Flow8.DevosSeed.SignedRim

/-! Descend a signed rim whose displayed vertices have singleton
fibres. All concrete edge and vertex lists are preserved. -/

namespace Flow8.DevosSeed.LinkageObstruction.SignedRim

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A B F : Finset E} {k : ℕ}
variable (S : SignedRim (G.supportQuotient B F) Finset.univ k)

structure SingletonFibres (A : Finset E) : Prop where
  rim : ∀ i, ∃ v, G.supportFibre B (S.rim.v i) = {v}
  link : ∀ i x, x ∈ (S.link i).vertices → ∃ v, G.supportFibre B x = {v}
  degree : ∀ i x, x ∈ (S.link i).vertices →
    x ≠ S.terminal (i,false) → x ≠ S.terminal (i,true) →
      G.subgraphDegree A (G.fibreRepresentative B x) = 2

variable (H : S.SingletonFibres A)

noncomputable def liftedFrame : CircularFrame G where
  n := S.rim.n
  count := S.rim.count
  v := G.fibreRepresentative B ∘ S.rim.v
  e := Subtype.val ∘ S.rim.e
  inj_v := (G.fibreRepresentative_injective B).comp S.rim.inj_v
  inj_e := Subtype.val_injective.comp S.rim.inj_e
  step := by
    intro i
    obtain ⟨b,h₀,h₁⟩ := S.rim.step i
    have hFirst : ∃ v, G.supportFibre B ((G.supportQuotient B F).vertex (S.rim.e i) b) = {v} := by
      rw [h₀]
      exact H.rim i
    have hLast : ∃ v, G.supportFibre B ((G.supportQuotient B F).vertex (S.rim.e i) (!b)) = {v} := by
      rw [h₁]
      exact H.rim (next i)
    exact ⟨b,(G.quotient_end_eq_fibreRepresentative (S.rim.e i) b hFirst).trans (congrArg _ h₀),
      (G.quotient_end_eq_fibreRepresentative (S.rim.e i) (!b) hLast).trans (congrArg _ h₁)⟩

@[simp] theorem liftedFrame_n : (S.liftedFrame H).n = S.rim.n := rfl

@[simp] theorem liftedFrame_v (i : Fin S.rim.n) :
    (S.liftedFrame H).v i = G.fibreRepresentative B (S.rim.v i) := rfl

@[simp] theorem liftedFrame_e (i : Fin S.rim.n) :
    (S.liftedFrame H).e i = (S.rim.e i).val := rfl

theorem liftedFrame_edgeSupport :
    (S.liftedFrame H).edgeSupport = traceSupport S.rim.edgeSupport := by
  classical
  ext e
  simp only [CircularFrame.edgeSupport,Finset.mem_image,Finset.mem_univ,true_and,
    S.liftedFrame_e,mem_traceSupport]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨S.rim.e i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨f,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem liftedFrame_vertexSupport :
    (S.liftedFrame H).vertexSupport =
      S.rim.vertexSupport.map ⟨G.fibreRepresentative B,G.fibreRepresentative_injective B⟩ := by
  classical
  ext v
  simp only [CircularFrame.vertexSupport,Finset.mem_image,Finset.mem_map,Finset.mem_univ,true_and,
    S.liftedFrame_v,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨S.rim.v i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨x,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

noncomputable def liftedLink (i : Fin k) :
    G.ActualWalk ((S.liftedFrame H).v (S.pos (i,false))) ((S.liftedFrame H).v (S.pos (i,true))) :=
  Classical.choose (G.exists_lift_walk_of_singleton_fibres B F (S.link i) (H.link i))

@[simp] theorem liftedLink_edges (i : Fin k) :
    (S.liftedLink H i).edges = (S.link i).edges.map Subtype.val :=
  (Classical.choose_spec (G.exists_lift_walk_of_singleton_fibres B F (S.link i) (H.link i))).1

@[simp] theorem liftedLink_vertices (i : Fin k) :
    (S.liftedLink H i).vertices = (S.link i).vertices.map (G.fibreRepresentative B) :=
  (Classical.choose_spec (G.exists_lift_walk_of_singleton_fibres B F (S.link i) (H.link i))).2

variable (hA : B ∪ F = A) (hBP : ∀ f ∈ B, ¬ G.negative f)

noncomputable def transport : SignedRim G A k := by
  classical
  have hFA : F ⊆ A := hA ▸ Finset.subset_union_right
  refine
    { rim := S.liftedFrame H
      pos := S.pos
      pos_inj := S.pos_inj
      alternate := S.alternate
      rim_in := ?_
      rim_positive := ?_
      link := S.liftedLink H
      link_simple := ?_
      link_in := ?_
      link_off_rim := ?_
      link_disjoint := ?_
      link_interior_off_rim := ?_
      link_interior_disjoint := ?_
      link_interior_degree := ?_
      link_negative := ?_
      negative_covered := ?_ }
  · rw [S.liftedFrame_edgeSupport H]
    exact (traceSupport_subset _).trans hFA
  · intro e he
    rw [S.liftedFrame_edgeSupport H] at he
    obtain ⟨e',he',rfl⟩ := (mem_traceSupport _ _).mp he
    exact S.rim_positive e' he'
  · intro i
    rw [S.liftedLink_vertices H]
    exact (S.link_simple i).map (G.fibreRepresentative_injective B)
  · intro i e he
    rw [S.liftedLink_edges H,List.mem_map] at he
    obtain ⟨f,_,rfl⟩ := he
    exact hFA f.property
  · intro i e he hn
    rw [S.liftedLink_edges H,List.mem_map] at he
    obtain ⟨f,hf,rfl⟩ := he
    rw [S.liftedFrame_edgeSupport H] at hn
    obtain ⟨g,hg,he⟩ := (mem_traceSupport _ _).mp hn
    exact S.link_off_rim i f hf ((Subtype.ext he : g = f) ▸ hg)
  · intro i j hij e hi hj
    rw [S.liftedLink_edges H,List.mem_map] at hi hj
    obtain ⟨f,hf,rfl⟩ := hi
    obtain ⟨g,hg,he⟩ := hj
    exact S.link_disjoint i j hij hf ((Subtype.ext he : g = f) ▸ hg)
  · intro i v hv hv₀ hv₁ hp
    rw [S.liftedLink_vertices H,List.mem_map] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    rw [S.liftedFrame_vertexSupport H] at hp
    obtain ⟨z,hz,hEq⟩ := Finset.mem_map.mp hp
    have hZW := G.fibreRepresentative_injective B hEq
    exact S.link_interior_off_rim i _ hw (fun h => hv₀ (congrArg _ h))
      (fun h => hv₁ (congrArg _ h)) (hZW ▸ hz)
  · intro i j hij v hi hj
    rw [S.liftedLink_vertices H,List.mem_map] at hi hj
    obtain ⟨x,hx,rfl⟩ := hi
    obtain ⟨y,hy,hEq⟩ := hj
    exact S.link_interior_disjoint i j hij x hx ((G.fibreRepresentative_injective B hEq) ▸ hy)
  · intro i v hv hv₀ hv₁
    rw [S.liftedLink_vertices H,List.mem_map] at hv
    obtain ⟨x,hx,rfl⟩ := hv
    exact H.degree i x hx (fun h => hv₀ (congrArg _ h)) (fun h => hv₁ (congrArg _ h))
  · intro i
    obtain ⟨e,he,hN,hOnly⟩ := S.link_negative i
    refine ⟨e.val,by rw [S.liftedLink_edges H]; exact List.mem_map_of_mem he,hN,?_⟩
    intro f hf hN'
    rw [S.liftedLink_edges H,List.mem_map] at hf
    obtain ⟨q,hq,rfl⟩ := hf
    exact congrArg Subtype.val (hOnly q hq hN')
  · intro e he hN
    have he' : e ∈ F := (Finset.mem_union.mp (hA.symm ▸ he)).resolve_left (fun h => hBP e h hN)
    obtain ⟨i,hi⟩ := S.negative_covered ⟨e,he'⟩ (Finset.mem_univ _) hN
    refine ⟨i,?_⟩
    rw [S.liftedLink_edges H]
    exact List.mem_map_of_mem hi

@[simp] theorem transport_rim : (S.transport H hA hBP).rim = S.liftedFrame H := rfl
@[simp] theorem transport_pos (j : Fin k × Bool) : (S.transport H hA hBP).pos j = S.pos j := rfl
@[simp] theorem transport_link_edges (i : Fin k) :
    ((S.transport H hA hBP).link i).edges = (S.link i).edges.map Subtype.val := S.liftedLink_edges H i
@[simp] theorem transport_link_vertices (i : Fin k) :
    ((S.transport H hA hBP).link i).vertices = (S.link i).vertices.map (G.fibreRepresentative B) :=
  S.liftedLink_vertices H i

theorem transport_interior (i : Fin k) :
    (S.transport H hA hBP).interior i =
      (S.interior i).map ⟨G.fibreRepresentative B,G.fibreRepresentative_injective B⟩ := by
  classical
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  ext v
  rw [(S.transport H hA hBP).mem_interior,Finset.mem_map]
  simp only [transport_link_vertices,List.mem_map,Function.Embedding.coeFn_mk]
  change ((∃ w, w ∈ (S.link i).vertices ∧ G.fibreRepresentative B w = v) ∧
      v ≠ G.fibreRepresentative B (S.terminal (i,false)) ∧
      v ≠ G.fibreRepresentative B (S.terminal (i,true))) ↔ _
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,h₀,h₁⟩
    exact ⟨w,(S.mem_interior i w).mpr ⟨hw,fun h => h₀ (congrArg _ h),fun h => h₁ (congrArg _ h)⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hw,h₀,h₁⟩ := (S.mem_interior i w).mp hw
    exact ⟨⟨w,hw,rfl⟩,fun h => h₀ (G.fibreRepresentative_injective B h),
      fun h => h₁ (G.fibreRepresentative_injective B h)⟩

@[simp] theorem transport_subdivisionCount (i : Fin k) :
    (S.transport H hA hBP).subdivisionCount i = S.subdivisionCount i := by
  rw [SignedRim.subdivisionCount,S.transport_interior H hA hBP,Finset.card_map]
  rfl

end Flow8.DevosSeed.LinkageObstruction.SignedRim
