import Flow8.DevosSeed.LLZInduction
import Flow8.DevosSeed.ClaimFiveTrail

/-! The first assertion of LLZ Claim 6.4: the two endpoints of the
newly marked pair cannot be identified in a partial contraction. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval
open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

variable {V E : Type*} (G : SignedGraph V E)

private theorem arc_incident_index {n : ℕ} {a b i : Fin n} (hab : a ≠ b)
    (hi : ArcEdgeIndex a b i) (r : Fin n) (hr : r = i ∨ r = next i) :
    r = a ∨ r = b ∨ InOpenCyclicArc a b r := by
  have hA := a.isLt
  have hB := b.isLt
  have hI := i.isLt
  have ha : a.val ≠ b.val := fun he => hab (Fin.ext he)
  by_cases h : a < b
  · have hs : a.val ≤ b.val := h.le
    rcases hr with hir | hir
    · subst r
      simp only [InOpenCyclicArc, if_pos h, ArcEdgeIndex, if_pos hs] at hi ⊢
      by_cases e : i = a
      · exact Or.inl e
      · have en : i.val ≠ a.val := fun q => e (Fin.ext q)
        exact Or.inr (Or.inr ⟨by omega,hi.2⟩)
    · subst r
      simp only [InOpenCyclicArc, if_pos h, ArcEdgeIndex, if_pos hs] at hi ⊢
      have hN : i.val + 1 ≠ n := by omega
      have hV : (next i).val = i.val + 1 := by simp [next,hN]
      by_cases e : next i = b
      · exact Or.inr (Or.inl e)
      · have en : (next i).val ≠ b.val := fun q => e (Fin.ext q)
        exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  · have hs : ¬ a.val ≤ b.val := by omega
    rcases hr with hir | hir
    · subst r
      simp only [InOpenCyclicArc, if_neg h, ArcEdgeIndex, if_neg hs] at hi ⊢
      by_cases e : i = a
      · exact Or.inl e
      · have en : i.val ≠ a.val := fun q => e (Fin.ext q)
        exact Or.inr (Or.inr (by omega))
    · subst r
      simp only [InOpenCyclicArc, if_neg h, ArcEdgeIndex, if_neg hs] at hi ⊢
      by_cases e : next i = b
      · exact Or.inr (Or.inl e)
      · have en : (next i).val ≠ b.val := fun q => e (Fin.ext q)
        exact Or.inr (Or.inr (by
          by_cases hN : i.val + 1 = n
          · have hV : (next i).val = 0 := by simp [next,hN]
            omega
          · have hV : (next i).val = i.val + 1 := by simp [next,hN]
            omega))

private theorem openArc_not_reverse {n : ℕ} {a b r : Fin n}
    (hab : a ≠ b) (h : InOpenCyclicArc a b r) : ¬ InOpenCyclicArc b a r := by
  intro h'
  rcases lt_trichotomy a b with hi | hi | hi
  · simp only [InOpenCyclicArc,if_pos hi,if_neg (not_lt_of_ge hi.le)] at h h'
    omega
  · exact hab hi
  · simp only [InOpenCyclicArc,if_neg (not_lt_of_ge hi.le),if_pos hi] at h h'
    omega

/-- On a concrete circle, between any two vertices there is an arc
avoiding a specified third vertex. The arc still stays on the circle. -/
theorem exists_circle_arc_in_perimeter_avoiding_vertex {n : ℕ} (c : Fin n → V) (eAt : Fin n → E)
    (hc : Function.Injective c) (he : Function.Injective eAt)
    (hs : ∀ i, ∃ b : Bool, G.vertex (eAt i) b = c i ∧ G.vertex (eAt i) (!b) = c (next i))
    {a b : Fin n} (hab : a ≠ b) {x : V} (ha : c a ≠ x) (hb : c b ≠ x) :
    ∃ p : G.ActualWalk (c a) (c b), x ∉ p.vertices ∧
      ∀ v ∈ p.vertices, ∃ i, c i = v := by
  have hFind (y z : Fin n) (hyz : y ≠ z) (hy : c y ≠ x) (hz : c z ≠ x)
      (hAvoid : ∀ i, c i = x → ¬ InOpenCyclicArc y z i) :
      ∃ p : G.ActualWalk (c y) (c z), x ∉ p.vertices ∧
        ∀ v ∈ p.vertices, ∃ i, c i = v := by
    obtain ⟨p,_,_,_,hP⟩ := exists_circular_simple_arc G c eAt hc he hs y z
    refine ⟨p,?_,?_⟩
    · intro hx
      obtain ⟨j,hj,hcJ⟩ := (hP x).mp hx
      rcases hj with hj | rfl
      · rcases arc_incident_index hyz hj j (Or.inl rfl) with rfl | rfl | hArc
        · exact hy hcJ
        · exact hz hcJ
        · exact hAvoid j hcJ hArc
      · exact hz hcJ
    · intro v hv
      obtain ⟨j,_,hJ⟩ := (hP v).mp hv
      exact ⟨j,hJ⟩
  by_cases hE : ∃ i, c i = x ∧ InOpenCyclicArc a b i
  · obtain ⟨i,hi,hArc⟩ := hE
    obtain ⟨p,hp,hRim⟩ := hFind b a hab.symm hb ha (fun j hj => by
      obtain rfl := hc (hj.trans hi.symm)
      exact openArc_not_reverse hab hArc)
    exact ⟨p.reverse,by simpa using hp,fun v hv => hRim v (by simpa using hv)⟩
  · exact hFind a b hab ha hb (fun i hi hh => hE ⟨i,hi,hh⟩)

theorem exists_circle_arc_avoiding_vertex {n : ℕ} (c : Fin n → V) (eAt : Fin n → E)
    (hc : Function.Injective c) (he : Function.Injective eAt)
    (hs : ∀ i, ∃ b : Bool, G.vertex (eAt i) b = c i ∧ G.vertex (eAt i) (!b) = c (next i))
    {a b : Fin n} (hab : a ≠ b) {x : V} (ha : c a ≠ x) (hb : c b ≠ x) :
    ∃ p : G.ActualWalk (c a) (c b), x ∉ p.vertices := by
  obtain ⟨p,hp,_⟩ := exists_circle_arc_in_perimeter_avoiding_vertex G c eAt hc he hs hab ha hb
  exact ⟨p,hp⟩

namespace PartialPairMinor

variable {G} [Fintype V] [DecidableEq V] [DecidableEq E]
    {A : Finset E} {k : ℕ} {T : PairTerminals V (k + 1)} (M : PartialPairMinor G A T)

/-- The extra pair has different quotient endpoints, without assuming
maximality. Otherwise its zero-step path and an old boundary path
avoiding its fiber lift to two prohibited original links. -/
theorem last_pair_not_merged (hk : 2 ≤ k) (hNo : ¬ HasWeakTwoLinks G A T) :
    M.owner (T (Fin.last k,false)) ≠ M.owner (T (Fin.last k,true)) := by
  classical
  intro hMerged
  let x := M.owner (T (Fin.last k,false))
  let B := M.boundary
  have hInj : Function.Injective (M.owner ∘ initialPairs T) := by
    intro a b he
    apply B.positionDistinct
    exact B.vertexDistinct ((B.terminalAt a).trans (he.trans (B.terminalAt b).symm))
  have hOld : ∃ i : Fin k, ∀ b : Bool, M.owner (initialPairs T (i,b)) ≠ x := by
    by_contra hn
    have hWitness (i : Fin k) : ∃ b, M.owner (initialPairs T (i,b)) = x := by
      by_contra h
      exact hn ⟨i,fun b e => h ⟨b,e⟩⟩
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    obtain ⟨b,hb⟩ := hWitness i
    obtain ⟨c,hc⟩ := hWitness j
    have he : i = j := congrArg Prod.fst (hInj (hb.trans hc.symm))
    exact Nat.zero_ne_one (congrArg Fin.val he)
  obtain ⟨i,hi⟩ := hOld
  have hN : B.position (i,false) ≠ B.position (i,true) :=
    fun h => Bool.false_ne_true (congrArg Prod.snd (B.positionDistinct h))
  obtain ⟨p,hP⟩ := exists_circle_arc_avoiding_vertex M.H B.vertexAt B.edgeAt
    B.vertexDistinct B.edgeDistinct B.step hN
    (fun h => hi false ((B.terminalAt _).symm.trans h))
    (fun h => hi true ((B.terminalAt _).symm.trans h))
  let p' : M.H.ActualWalk (M.owner (T (i.castSucc,false))) (M.owner (T (i.castSucc,true))) :=
    p.cast (B.terminalAt _) (B.terminalAt _)
  let q' : M.H.ActualWalk (M.owner (T (Fin.last k,false))) (M.owner (T (Fin.last k,true))) :=
    (Remaining.Data.Walk.nil x).cast rfl hMerged
  apply M.no_vertexDisjointTwoLinks hNo
  refine ⟨i.castSucc,Fin.last k,(Fin.castSucc_lt_last i).ne,p',q',
    (fun _ _ => Finset.mem_univ _),(fun _ _ => Finset.mem_univ _),?_⟩
  intro y hy hy'
  have he : y = x := by simpa [q',vertices] using hy'
  exact hP (he ▸ (by simpa [p'] using hy))

end PartialPairMinor
end Flow8.DevosSeed.LinkageObstruction
