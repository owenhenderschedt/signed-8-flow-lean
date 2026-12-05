import Flow8.DevosSeed.SeriesCuts

/-! Paths between components after contraction can be projected and lifted
without identifying parallel edge labels. This is used for the cyclic
quotient of a two-edge-cut (series) class. -/

namespace Flow8.SignedGraph

open SimpleGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

abbrev supportComponent (B : Finset E) := (G.underlyingOn (↑B : Set E)).ConnectedComponent

noncomputable instance supportComponentDecEq (B : Finset E) : DecidableEq (G.supportComponent B) :=
  Classical.decEq _

def supportComponentOf (B : Finset E) (v : V) : G.supportComponent B :=
  (G.underlyingOn (↑B : Set E)).connectedComponentMk v

/-- The concrete quotient whose edges remain the original IDs of `F`. -/
def supportQuotient (B F : Finset E) : SignedGraph (G.supportComponent B) (↥F) where
  vertex e b := G.supportComponentOf B (G.vertex e.val b)
  outward e b := G.outward e.val b

/-- Pull a subset of quotient edge IDs back to the ambient edge type. -/
def traceSupport {F : Finset E} (D : Finset (↥F)) : Finset E :=
  D.map (Function.Embedding.subtype _)

@[simp] theorem mem_traceSupport {F : Finset E} (D : Finset (↥F)) (e : E) :
    e ∈ traceSupport D ↔ ∃ d ∈ D, d.val = e := by
  simp [traceSupport]

/-- A concrete actual walk gives an underlying walk on any edge support
containing all its edges. Loops may be discarded during this projection. -/
theorem reachable_of_actualWalk (B : Finset E) {x y : V} (p : G.ActualWalk x y)
    (hp : ∀ e ∈ p.edges, e ∈ B) : (G.underlyingOn (↑B : Set E)).Reachable x y := by
  induction p with
  | nil => exact .refl _
  | cons e b t ih =>
    exact (G.reachable_step_of_mem B e (hp e List.mem_cons_self) b).trans
      (ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)))

/-- A quotient route using the retained edge support `D` is equivalent to
an original route using `B` and the original IDs represented by `D`. -/
theorem reachable_supportQuotient_iff (B F : Finset E) (D : Finset (↥F)) (x y : V) :
    ((G.supportQuotient B F).underlyingOn (↑D : Set (↥F))).Reachable
      (G.supportComponentOf B x) (G.supportComponentOf B y) ↔
    (G.underlyingOn (↑(B ∪ traceSupport D) : Set E)).Reachable x y := by
  classical
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  let Q := G.supportQuotient B F
  let R := Q.underlyingOn (↑D : Set (↥F))
  let A := B ∪ traceSupport D
  let H := G.underlyingOn (↑A : Set E)
  let q := G.supportComponentOf B
  have hBQ {u v : V} (h : q u = q v) : H.Reachable u v :=
    (ConnectedComponent.exact h).mono' (G.underlyingOn_mono_finite Finset.subset_union_left)
  constructor
  · rintro ⟨p⟩
    have lift {u v} (p : R.Walk u v) : ∀ (a b : V), q a = u → q b = v → H.Reachable a b := by
      induction p with
      | nil =>
        intro a b ha hb
        exact hBQ (ha.trans hb.symm)
      | cons hs _ ih =>
        intro a b ha hb
        obtain ⟨_,e,he,i,h₀,h₁⟩ := hs
        let a' := G.vertex e.val i
        let b' := G.vertex e.val (!i)
        have heA : e.val ∈ A := Finset.mem_union.mpr (Or.inr ((mem_traceSupport D _).mpr ⟨e,he,rfl⟩))
        exact (hBQ (ha.trans h₀.symm : q a = q a')).trans
          ((G.reachable_step_of_mem A e.val heA i).trans (ih b' b h₁ hb))
    exact lift p x y rfl rfl
  · rintro ⟨p⟩
    have project {u v} (p : H.Walk u v) : R.Reachable (q u) (q v) := by
      induction p with
      | nil => exact .refl _
      | cons hs p ih =>
        apply SimpleGraph.Reachable.trans _ ih
        obtain ⟨_,e,he,i,h₀,h₁⟩ := hs
        rw [← h₀, ← h₁]
        rcases Finset.mem_union.mp he with hb | hd
        · rw [show q (G.vertex e i) = q (G.vertex e (!i)) from
              ConnectedComponent.sound (G.reachable_step_of_mem B e hb i)]
        · obtain ⟨d,hdD,hdE⟩ := (mem_traceSupport D _).mp hd
          exact hdE ▸ Q.reachable_step_of_mem D d hdD i
    exact project p

end Flow8.SignedGraph
