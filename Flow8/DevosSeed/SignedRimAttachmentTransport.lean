import Flow8.DevosSeed.SignedRimTransport

/-! Removing the displayed edges commutes with taking the positive
quotient, and attachment-component identities therefore transport. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem traceSupport_union {F : Finset E} (X Y : Finset ↥F) :
    traceSupport (X ∪ Y) = traceSupport X ∪ traceSupport Y := by
  unfold traceSupport
  rw [Finset.map_union]

theorem union_trace_remaining_eq_sdiff {A B F : Finset E} (hA : B ∪ F = A)
    (hBF : Disjoint B F) (D : Finset ↥F) :
    B ∪ traceSupport (Finset.univ \ D) = A \ traceSupport D := by
  classical
  have hNe : ∀ f ∈ B, f ∉ traceSupport D := fun f hf hf' =>
    Finset.disjoint_left.mp hBF hf ((traceSupport_subset _) hf')
  have hVal (f : ↥F) : f.val ∈ traceSupport D ↔ f ∈ D := by
    constructor
    · intro h
      obtain ⟨f',hf',hEq⟩ := (mem_traceSupport D _).mp h
      exact (Subtype.ext hEq : f' = f) ▸ hf'
    · intro h
      exact (mem_traceSupport D _).mpr ⟨f,h,rfl⟩
  ext f
  rw [Finset.mem_union,Finset.mem_sdiff,← hA,Finset.mem_union]
  constructor
  · rintro (hf | hf)
    · exact ⟨Or.inl hf,hNe f hf⟩
    · obtain ⟨e,he,rfl⟩ := (mem_traceSupport (Finset.univ \ D) _).mp hf
      exact ⟨Or.inr e.property,fun hm => (Finset.mem_sdiff.mp he).2 ((hVal e).mp hm)⟩
  · rintro ⟨hf | hf,hn⟩
    · exact Or.inl hf
    · let e : ↥F := ⟨f,hf⟩
      exact Or.inr ((mem_traceSupport _ _).mpr
        ⟨e,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => hn ((hVal e).mpr h)⟩,rfl⟩)

end Flow8.SignedGraph

namespace Flow8.DevosSeed.LinkageObstruction.SignedRim

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A B F : Finset E} {k : ℕ}
variable (S : SignedRim (G.supportQuotient B F) Finset.univ k)
variable (H : S.SingletonFibres A) (hA : B ∪ F = A) (hBP : ∀ f ∈ B, ¬ G.negative f)

theorem transport_link_edgeFinset (i : Fin k) :
    ((S.transport H hA hBP).link i).edges.toFinset = traceSupport (S.link i).edges.toFinset := by
  ext f
  simp only [List.mem_toFinset,S.transport_link_edges H hA hBP,List.mem_map,mem_traceSupport]

theorem transport_twoLinks_attachment_set (hBF : Disjoint B F) (i j : Fin k) :
    A \ ((S.transport H hA hBP).rim.edgeSupport ∪
      (((S.transport H hA hBP).link i).edges.toFinset ∪
       ((S.transport H hA hBP).link j).edges.toFinset)) =
    B ∪ traceSupport (Finset.univ \ (S.rim.edgeSupport ∪
      ((S.link i).edges.toFinset ∪ (S.link j).edges.toFinset))) := by
  have hR : (S.transport H hA hBP).rim.edgeSupport = traceSupport S.rim.edgeSupport :=
    S.liftedFrame_edgeSupport H
  rw [hR, S.transport_link_edgeFinset H hA hBP,S.transport_link_edgeFinset H hA hBP,
    ← traceSupport_union,← traceSupport_union, union_trace_remaining_eq_sdiff hA hBF]

theorem nonInterlacing_transport_twoLinks (hBF : Disjoint B F) (i j : Fin k)
    (hNo : NonInterlacing (fun t =>
      ((G.supportQuotient B F).underlyingOn (↑(Finset.univ \ (S.rim.edgeSupport ∪
        ((S.link i).edges.toFinset ∪ (S.link j).edges.toFinset))) : Set ↥F)).connectedComponentMk
        (S.rim.v t))) :
    NonInterlacing (fun t =>
      (G.underlyingOn (↑(A \ ((S.transport H hA hBP).rim.edgeSupport ∪
        (((S.transport H hA hBP).link i).edges.toFinset ∪
         ((S.transport H hA hBP).link j).edges.toFinset))) : Set E)).connectedComponentMk
        ((S.transport H hA hBP).rim.v t)) := by
  let D := Finset.univ \ (S.rim.edgeSupport ∪ ((S.link i).edges.toFinset ∪ (S.link j).edges.toFinset))
  let Q := (G.supportQuotient B F).underlyingOn (↑D : Set ↥F)
  let R := G.underlyingOn (↑(B ∪ traceSupport D) : Set E)
  let q (t : Fin S.rim.n) := Q.connectedComponentMk (S.rim.v t)
  let r (t : Fin S.rim.n) := R.connectedComponentMk (G.fibreRepresentative B (S.rim.v t))
  have hEq (a b : Fin S.rim.n) : q a = q b ↔ r a = r b := by
    have hr := G.reachable_supportQuotient_iff B F D
      (G.fibreRepresentative B (S.rim.v a)) (G.fibreRepresentative B (S.rim.v b))
    rw [G.componentOf_fibreRepresentative,G.componentOf_fibreRepresentative] at hr
    exact ⟨fun h => ConnectedComponent.sound (hr.mp (ConnectedComponent.exact h)),
      fun h => ConnectedComponent.sound (hr.mpr (ConnectedComponent.exact h))⟩
  rw [S.transport_twoLinks_attachment_set H hA hBP hBF i j]
  change NonInterlacing r
  intro a b c d hab hbc hcd ha hb
  exact (hEq a b).mp (hNo a b c d hab hbc hcd ((hEq a c).mpr ha) ((hEq b d).mpr hb))

end Flow8.DevosSeed.LinkageObstruction.SignedRim
