import Flow8.DevosSeed.LLZSpliceDetours
import Flow8.DevosSeed.LLZLastOnBoundary

/-! If the complementary perimeter arc is restored, exactly those
detour components touching it coalesce. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.Remaining.Data.Walk

variable {V E : Type*} (G : SignedGraph V E)

theorem reachable_of_actualWalk_on_set (A : Set E) {u v : V}
    (p : G.ActualWalk u v) (hp : ∀ e ∈ p.edges, e ∈ A) :
    (G.underlyingOn A).Reachable u v := by
  induction p with
  | nil => exact .refl _
  | cons e b t ih =>
    exact (G.reachable_step_on_set A e (hp e List.mem_cons_self) b).trans
      (ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)))

/-- Merge into one distinguished label all base components that
intersect the given set of vertices. -/
noncomputable def mergedComponentLabel (P : Set E) (X : Set V) (v : V) :
    Option (G.underlyingOn P).ConnectedComponent := by
  classical
  exact if ∃ w ∈ X, (G.underlyingOn P).Reachable v w then none
    else some ((G.underlyingOn P).connectedComponentMk v)

theorem mergedComponentLabel_eq_none (P : Set E) (X : Set V) (v : V) :
    G.mergedComponentLabel P X v = none ↔ ∃ w ∈ X, (G.underlyingOn P).Reachable v w := by
  classical
  by_cases h : ∃ w ∈ X, (G.underlyingOn P).Reachable v w <;> simp [mergedComponentLabel,h]

/-- Adding edges only between vertices of a set which becomes
connected merges precisely the components meeting that set. -/
theorem mergedComponentLabel_exact {P Q : Set E} (hPQ : P ⊆ Q) (X : Set V)
    (hNew : ∀ e ∈ Q, e ∉ P → ∀ b, G.vertex e b ∈ X)
    (hX : ∀ u ∈ X, ∀ v ∈ X, (G.underlyingOn Q).Reachable u v)
    (u v : V) :
    G.mergedComponentLabel P X u = G.mergedComponentLabel P X v ↔
      (G.underlyingOn Q).Reachable u v := by
  classical
  let R := G.underlyingOn P
  let S := G.underlyingOn Q
  let touched (u : V) := ∃ w ∈ X, R.Reachable u w
  let lab := G.mergedComponentLabel P X
  have hMono : R ≤ S := by
    intro a b h
    obtain ⟨hn,e,he,d,hs,ht⟩ := h
    exact ⟨hn,e,hPQ he,d,hs,ht⟩
  constructor
  · intro h
    change lab u = lab v at h
    by_cases hu : touched u <;> by_cases hv : touched v
    · obtain ⟨a,ha,hU⟩ := hu
      obtain ⟨b,hb,hV⟩ := hv
      exact (hU.mono' hMono).trans ((hX a ha b hb).trans (hV.mono' hMono).symm)
    · simp [lab,mergedComponentLabel,touched,R,hu,hv] at h
    · simp [lab,mergedComponentLabel,touched,R,hu,hv] at h
    · have hh : R.connectedComponentMk u = R.connectedComponentMk v := by
        simpa [lab,mergedComponentLabel,touched,R,hu,hv] using h
      exact (ConnectedComponent.exact hh).mono' hMono
  · rintro ⟨p⟩
    have hStep {a b : V} (he : S.Adj a b) : lab a = lab b := by
      obtain ⟨hn,e,he,d,ha,hb⟩ := he
      by_cases hm : e ∈ P
      · have hR : R.Reachable a b := by
          rw [← ha,← hb]
          exact G.reachable_step_on_set P e hm d
        have hi : touched a ↔ touched b := by
          constructor
          · rintro ⟨w,hw,hr⟩
            exact ⟨w,hw,hR.symm.trans hr⟩
          · rintro ⟨w,hw,hr⟩
            exact ⟨w,hw,hR.trans hr⟩
        by_cases h : touched a
        · have h' : touched b := hi.mp h
          simp [lab,mergedComponentLabel,R,touched,h,h']
        · have h' : ¬ touched b := fun hh => h (hi.mpr hh)
          simp [lab,mergedComponentLabel,R,touched,h,h',ConnectedComponent.sound hR]
      · have ha' : touched a := ⟨a,ha ▸ hNew e he hm d,.refl _⟩
        have hb' : touched b := ⟨b,hb ▸ hNew e he hm (!d),.refl _⟩
        simp [lab,mergedComponentLabel,R,touched,ha',hb']
    induction p with
    | nil => rfl
    | cons h p ih => exact (hStep h).trans ih

end Flow8.SignedGraph

namespace Flow8.DevosSeed.LinkageObstruction.OrderedBoundary

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data.Walk
open SimpleGraph

variable {U L : Type*} {F : SignedGraph U L} {k : ℕ} {T : PairTerminals U k}
    (C : OrderedBoundary F T)

def fullDetourSet : Set L := {e | ∀ i, C.edgeAt i ≠ e}

def prefixDetourSet (b : Fin C.length) : Set L := {e | ∀ j, j < b → C.edgeAt j ≠ e}

def complementaryVertices (b : Fin C.length) : Set U :=
  {v | ∃ j, (j.val = 0 ∨ b ≤ j) ∧ C.vertexAt j = v}

noncomputable def prefixDetourLabel (b : Fin C.length) (v : U) :
    Option (F.underlyingOn C.fullDetourSet).ConnectedComponent :=
  F.mergedComponentLabel C.fullDetourSet (C.complementaryVertices b) v

theorem prefixDetourLabel_eq_none_of_complement {b : Fin C.length} {v : U}
    (h : v ∈ C.complementaryVertices b) : C.prefixDetourLabel b v = none := by
  exact (F.mergedComponentLabel_eq_none _ _ _).mpr ⟨v,h,.refl _⟩

theorem prefixDetourLabel_at_prefix (b : Fin C.length) (i : Fin (b.val + 1)) :
    C.prefixDetourLabel b (C.vertexAt (prefixIndex b i)) =
      mergedPrefix (fun j => (F.underlyingOn C.fullDetourSet).connectedComponentMk (C.vertexAt j)) b i := by
  classical
  let v := C.vertexAt (prefixIndex b i)
  let R := F.underlyingOn C.fullDetourSet
  have h₁ : (∃ w ∈ C.complementaryVertices b, R.Reachable v w) ↔
      meetsComplement (fun j => R.connectedComponentMk (C.vertexAt j)) b (R.connectedComponentMk v) := by
    constructor
    · rintro ⟨w,⟨j,hJ,rfl⟩,hr⟩
      exact ⟨j,hJ,(ConnectedComponent.sound hr).symm⟩
    · rintro ⟨j,hJ,hEq⟩
      exact ⟨C.vertexAt j,⟨j,hJ,rfl⟩,ConnectedComponent.exact hEq.symm⟩
  simp only [prefixDetourLabel,mergedComponentLabel,mergedPrefix]
  exact if_congr h₁ rfl rfl

/-- Relating the finite merged-prefix labels to actual components after
deleting only the preserved prefix edges. -/
theorem prefixDetourLabel_exact (b : Fin C.length) (hb : 0 < b.val) (u v : U) :
    C.prefixDetourLabel b u = C.prefixDetourLabel b v ↔
      (F.underlyingOn (C.prefixDetourSet b)).Reachable u v := by
  classical
  let X := C.complementaryVertices b
  let Q := C.prefixDetourSet b
  have hP : C.fullDetourSet ⊆ Q := fun e he j _ => he j
  have hNew : ∀ e ∈ Q, e ∉ C.fullDetourSet → ∀ s, F.vertex e s ∈ X := by
    intro e he hOut s
    have heq : ∃ j, C.edgeAt j = e := by
      by_contra hh
      exact hOut (fun j e => hh ⟨j,e⟩)
    obtain ⟨j,rfl⟩ := heq
    have hj : b ≤ j := le_of_not_gt (fun hh => he j hh rfl)
    obtain ⟨d,h₁,h₂⟩ := C.step j
    have hN : (next j).val = 0 ∨ b ≤ next j := by
      by_cases h : j.val + 1 = C.length
      · exact Or.inl (by simp [next,h])
      · apply Or.inr
        have hh : (next j).val = j.val + 1 := by simp [next,h]
        change b.val ≤ (next j).val
        rw [hh]
        omega
    have hEither : s = d ∨ s = !d := by cases s <;> cases d <;> simp
    rcases hEither with rfl | rfl
    · exact ⟨j,Or.inr hj,h₁.symm⟩
    · exact ⟨next j,hN,h₂.symm⟩
  have hX : ∀ u ∈ X, (F.underlyingOn Q).Reachable (C.vertexAt b) u := by
    let z : Fin C.length := ⟨0,Nat.zero_lt_of_lt b.isLt⟩
    obtain ⟨p,_,_,hE,hV⟩ := exists_circular_simple_arc F C.vertexAt C.edgeAt
      C.vertexDistinct C.edgeDistinct C.step b z
    have hPE (e : L) (he : e ∈ p.edges) : e ∈ Q := by
      obtain ⟨j,hJ,rfl⟩ := (hE e).mp he
      intro i hi hEq
      have heq := C.edgeDistinct hEq
      have hJb : b ≤ j := by
        have hNZ : ¬ b.val ≤ z.val := by change ¬ b.val ≤ 0; omega
        simpa [ArcEdgeIndex,hNZ,z] using hJ
      exact (not_lt_of_ge hJb) (heq ▸ hi)
    intro u hu
    obtain ⟨j,hJ,rfl⟩ := hu
    have hJ' : ArcVertexIndex b z j := (arcVertexIndex_to_zero b j hb).mpr hJ.symm
    have hMem := (hV _).mpr ⟨j,hJ',rfl⟩
    obtain ⟨l,r,hp⟩ := p.exists_splitAt hMem
    exact F.reachable_of_actualWalk_on_set Q l
      (fun e he => hPE e (hp.symm ▸ (edges_append l r).symm ▸ List.mem_append_left _ he))
  exact F.mergedComponentLabel_exact hP X hNew
    (fun a ha b hb => (hX a ha).symm.trans (hX b hb)) u v

end Flow8.DevosSeed.LinkageObstruction.OrderedBoundary
