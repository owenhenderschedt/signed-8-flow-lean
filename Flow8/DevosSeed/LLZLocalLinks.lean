import Flow8.DevosSeed.LLZRefineFiber

/-! The local non-linkage input for the replacement of a cubic
contracted vertex in LLZ Claim 6.6. Three exterior arms lift without
using edges internal to the replaced fiber. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

variable {V E W : Type*} (G : SignedGraph V E)

/-- Convert a pair of supported edge-disjoint walks to honest links. -/
theorem weakLinks_of_disjoint_walks
    [Fintype V] [DecidableEq V] [DecidableEq E]
    {A : Finset E} {k : ℕ} {T : PairTerminals V k} {i j : Fin k}
    (hij : i ≠ j) (p : G.ActualWalk (T (i,false)) (T (i,true)))
    (q : G.ActualWalk (T (j,false)) (T (j,true)))
    (hp : ∀ e ∈ p.edges, e ∈ A) (hq : ∀ e ∈ q.edges, e ∈ A)
    (hDis : ∀ e ∈ p.edges, e ∉ q.edges) : HasWeakTwoLinks G A T := by
  obtain ⟨p',_,hpD,hp'⟩ := G.exists_actual_path_of_reachable p.edges.toFinset
    (G.reachable_of_actualWalk _ p (fun e he => List.mem_toFinset.mpr he))
  obtain ⟨q',_,hqD,hq'⟩ := G.exists_actual_path_of_reachable q.edges.toFinset
    (G.reachable_of_actualWalk _ q (fun e he => List.mem_toFinset.mpr he))
  exact ⟨i,j,hij,p',q',hpD,hqD,
    fun e he => hp e (List.mem_toFinset.mp (hp' e he)),
    fun e he => hq e (List.mem_toFinset.mp (hq' e he)),
    fun e he hf => hDis e (List.mem_toFinset.mp (hp' e he))
      (List.mem_toFinset.mp (hq' e hf))⟩

/-- A retained edge leaves a designated fiber at its indicated end,
then its quotient tail stays outside that fiber. -/
structure FiberArm {R : Finset E} (owner : V → W) (x : W) (z : V) where
  edge : ↥R
  bit : Bool
  starts : owner (G.vertex edge.val bit) = x
  tail : (quotientBy G owner R).ActualWalk
    (owner (G.vertex edge.val (!bit))) (owner z)
  avoids : x ∉ tail.vertices

namespace FiberArm

variable {G} {A R : Finset E} {owner : V → W} {x : W} {z : V}

abbrev port (a : FiberArm G (R := R) owner x z) : V := G.vertex a.edge.val a.bit

/-- The trace records enough of each original edge to recover exterior arm
disjointness without assuming the lifted paths have disjoint vertices. -/
def Trace (a : FiberArm G (R := R) owner x z) (A : Finset E)
    (p : G.ActualWalk a.port z) : Prop :=
  ∀ e ∈ p.edges, e ∈ A ∧
    (∃ b : Bool, owner (G.vertex e b) ∈ a.tail.vertices) ∧
    ∀ b, owner (G.vertex e b) ≠ x → owner (G.vertex e b) ∈ a.tail.vertices

theorem exists_lift (a : FiberArm G (R := R) owner x z)
    (h : G.SupportContraction A owner R) : ∃ p : G.ActualWalk a.port z, a.Trace A p := by
  obtain ⟨q,hq⟩ := h.exists_lift_walk a.tail (G.vertex a.edge.val (!a.bit)) z rfl rfl
  let p : G.ActualWalk a.port z := .cons a.edge.val a.bit q
  refine ⟨p,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · refine ⟨h.retained_subset a.edge.property,⟨!a.bit,a.tail.start_mem_vertices⟩,?_⟩
    intro b hb
    have hAlt : b = a.bit ∨ b = !a.bit := by cases b <;> cases a.bit <;> simp
    rcases hAlt with rfl | rfl
    · exact (hb a.starts).elim
    · exact a.tail.start_mem_vertices
  · obtain ⟨heA,hv⟩ := hq e he
    refine ⟨?_,⟨false,hv false⟩,fun b _ => hv b⟩
    rcases heA with hInt | ⟨d,_,rfl⟩
    · exact hInt.1
    · exact h.retained_subset d.property

theorem Trace.disjoint_fiber {a : FiberArm G (R := R) owner x z} {p : G.ActualWalk a.port z}
    (hp : a.Trace A p) (h : G.SupportContraction A owner R) :
    ∀ e ∈ p.edges, e ∉ G.fiberEdges h x := by
  intro e he hInt
  obtain ⟨b,hb⟩ := (hp e he).2.1
  exact a.avoids (G.own_fiber_edge hInt b ▸ hb)

theorem Trace.disjoint_of_tails {z' : V}
    {a : FiberArm G (R := R) owner x z} {p : G.ActualWalk a.port z}
    {b : FiberArm G (R := R) owner x z'} {q : G.ActualWalk b.port z'}
    (hp : a.Trace A p) (hq : b.Trace A q)
    (hDis : ∀ v ∈ a.tail.vertices, v ∉ b.tail.vertices) :
    ∀ e ∈ p.edges, e ∉ q.edges := by
  intro e he hf
  obtain ⟨i,hi⟩ := (hp e he).2.1
  have hn : owner (G.vertex e i) ≠ x := fun eq => a.avoids (eq ▸ hi)
  exact hDis _ hi ((hq e hf).2.2 i hn)

end FiberArm

/-- LLZ (6.6.2). If the three exterior arms are disjoint after omitting
the fiber, two local edge-disjoint connectors would give prohibited
weak links in the original graph. The local pairings are the new
terminal to its exterior arm, and the two old-pair arms to one another. -/
theorem no_local_three_arm_linkage
    [Fintype V] [DecidableEq V] [DecidableEq E]
    {A R : Finset E} {owner : V → W} {x : W} {k : ℕ} {T : PairTerminals V k}
    (hc : G.SupportContraction A owner R) (hn : ¬ HasWeakTwoLinks G A T)
    {i j : Fin k} (hij : i ≠ j)
    (a : FiberArm G (R := R) owner x (T (i,true)))
    (b : FiberArm G (R := R) owner x (T (j,false)))
    (c : FiberArm G (R := R) owner x (T (j,true)))
    (hab : ∀ v ∈ a.tail.vertices, v ∉ b.tail.vertices)
    (hac : ∀ v ∈ a.tail.vertices, v ∉ c.tail.vertices)
    (p : G.ActualWalk (T (i,false)) a.port) (q : G.ActualWalk b.port c.port)
    (hp : ∀ e ∈ p.edges, e ∈ G.fiberEdges hc x)
    (hq : ∀ e ∈ q.edges, e ∈ G.fiberEdges hc x)
    (hDis : ∀ e ∈ p.edges, e ∉ q.edges) : False := by
  obtain ⟨a',ha⟩ := a.exists_lift hc
  obtain ⟨b',hb⟩ := b.exists_lift hc
  obtain ⟨c',hc'⟩ := c.exists_lift hc
  let P := p.append a'
  let Q := (b'.reverse.append q).append c'
  have hL : G.fiberEdges hc x ⊆ A := fun e he => ((G.mem_fiberEdges hc x e).mp he).1
  have hpS : ∀ e ∈ P.edges, e ∈ A := by
    intro e he
    simp only [P,edges_append,List.mem_append] at he
    exact he.elim (fun h => hL (hp e h)) (fun h => (ha e h).1)
  have hqS : ∀ e ∈ Q.edges, e ∈ A := by
    intro e he
    simp only [Q,edges_append,edges_reverse,List.mem_append,List.mem_reverse] at he
    rcases he with (h | h) | h
    · exact (hb e h).1
    · exact hL (hq e h)
    · exact (hc' e h).1
  apply hn (weakLinks_of_disjoint_walks G hij P Q hpS hqS ?_)
  intro e he₁ he₂
  simp only [P,edges_append,List.mem_append] at he₁
  simp only [Q,edges_append,edges_reverse,List.mem_append,List.mem_reverse] at he₂
  rcases he₁ with hp' | ha'
  · rcases he₂ with (hb' | hq') | hc''
    · exact hb.disjoint_fiber hc e hb' (hp e hp')
    · exact hDis e hp' hq'
    · exact hc'.disjoint_fiber hc e hc'' (hp e hp')
  · rcases he₂ with (hb' | hq') | hc''
    · exact ha.disjoint_of_tails hb hab e ha' hb'
    · exact ha.disjoint_fiber hc e ha' (hq e hq')
    · exact ha.disjoint_of_tails hc' hac e ha' hc''

end Flow8.DevosSeed.LinkageObstruction
