import Flow8.DevosSeed.StructureInterval
import Flow8.DevosSeed.StructureLinks
import Flow8.DevosSeed.LinkageCycle
import Flow8.DevosSeed.UnbalancedCircuits

/-! A finite, topology-free interface for the ordering conclusion needed
from Lu–Luo–Zhang. The two classical linkage principles at the bottom are
propositions, not declared theorems or axioms. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

variable {V E : Type*} (G : SignedGraph V E)

abbrev PairTerminals (V : Type*) (k : ℕ) := Fin k × Bool → V

/-- Edge-disjoint links between two specified pairs in the selected
concrete edge support. The graph may have parallel edges. -/
def HasWeakTwoLinks (A : Finset E) {k : ℕ} (T : PairTerminals V k) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧
    ∃ (p : G.ActualWalk (T (i, false)) (T (i, true)))
      (q : G.ActualWalk (T (j, false)) (T (j, true))),
      p.edges.Nodup ∧ q.edges.Nodup ∧
      (∀ e ∈ p.edges, e ∈ A) ∧ (∀ e ∈ q.edges, e ∈ A) ∧
      ∀ e ∈ p.edges, e ∉ q.edges

/-- Open arc, measured forward in the circular order. -/
def InOpenCyclicArc {n : ℕ} (a b x : Fin n) : Prop :=
  if a < b then a < x ∧ x < b else a < x ∨ x < b

/-- Endpoint pairs alternate on a common cyclic order, independently of
which end is named first in either pair. -/
def Alternating {k n : ℕ} (p : Fin k × Bool → Fin n) : Prop :=
  ∀ i j : Fin k, i ≠ j →
    InOpenCyclicArc (p (i, false)) (p (i, true)) (p (j, false)) ≠
      InOpenCyclicArc (p (i, false)) (p (i, true)) (p (j, true))

/-- The graph after an identified contraction. The retained edge IDs
are those from the original graph. -/
def quotientBy {W : Type*} (owner : V → W) (A : Finset E) : SignedGraph W ↥A where
  vertex e b := owner (G.vertex e.val b)
  outward e b := G.outward e.val b

/-- A circular-boundary certificate for a contracted graph. Planarity is
used in the manuscript only to get the noninterlacing conclusion. Here
that conclusion is explicit and finite. -/
structure OrderedBoundary {W J : Type*} (H : SignedGraph W J) {k : ℕ}
    (T : PairTerminals W k) where
  length : ℕ
  vertexAt : Fin length → W
  edgeAt : Fin length → J
  vertexDistinct : Function.Injective vertexAt
  edgeDistinct : Function.Injective edgeAt
  step : ∀ i, ∃ b : Bool,
    H.vertex (edgeAt i) b = vertexAt i ∧ H.vertex (edgeAt i) (!b) = vertexAt (next i)
  position : Fin k × Bool → Fin length
  positionDistinct : Function.Injective position
  terminalAt : ∀ i, vertexAt (position i) = T i
  alternate : Alternating position
  nonInterlacing : NonInterlacing (fun i =>
    (H.underlyingOn {e | ∀ j, edgeAt j ≠ e}).connectedComponentMk (vertexAt i))

/-- The weaker, finite output of the contraction theorem sufficient
for setting up the structural endgame. No topology is asserted here. -/
structure OrderedPairMinor (A : Finset E) {k : ℕ} (T : PairTerminals V k) where
  vertexCount : ℕ
  owner : V → Fin vertexCount
  ownerOnto : Function.Surjective owner
  retained : Finset E
  retainedSub : retained ⊆ A
  deletedInternal : ∀ e ∈ A, e ∉ retained →
    owner (G.vertex e false) = owner (G.vertex e true)
  connectedFiber : ∀ u v, owner u = owner v →
    ∃ p : G.ActualWalk u v, ∀ e ∈ p.edges, e ∈ A ∧ e ∉ retained
  twoConnected : Linkage.TwoConnected (quotientBy G owner retained).underlying
  terminalDegree : ∀ i, (quotientBy G owner retained).degree (owner (T i)) = 2
  otherDegree : ∀ v, (∀ i, owner (T i) ≠ v) → (quotientBy G owner retained).degree v = 3
  boundary : OrderedBoundary (quotientBy G owner retained) (owner ∘ T)

universe u

/-- Finite circular-order version of the two-pair Seymour–Thomassen
obstruction theorem. This is an exact target interface, not a proof. -/
def SeymourThomassenTwoPair : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V]
    (G : SignedGraph V E) (A : Finset E) (T : PairTerminals V 2),
    Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) →
    Function.Injective T → ¬ HasWeakTwoLinks G A T →
    Nonempty (OrderedPairMinor G A T)

/-- Finite circular-order version of Lu–Luo–Zhang's multiple weak
two-linkage theorem. Their proof uses the two-pair theorem as its base
case and a further contraction induction for additional pairs. -/
def LuLuoZhangMultiplePairs : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V]
    (G : SignedGraph V E) (A : Finset E) (k : ℕ) (T : PairTerminals V k),
    2 ≤ k → Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) →
    Function.Injective T → ¬ HasWeakTwoLinks G A T →
    Nonempty (OrderedPairMinor G A T)

theorem twoPair_of_multiple (h : LuLuoZhangMultiplePairs.{u}) : SeymourThomassenTwoPair.{u} := by
  intro V E _ _ _ G A T hG hT hN
  exact h V E G A 2 T (by decide) hG hT hN

end Flow8.DevosSeed.LinkageObstruction

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E)

omit [Fintype V] in
/-- In a loopless subcubic minimum signature, each negative edge end
is a distinct terminal even when the original graph is a multigraph. -/
theorem negative_terminals_injective_of_minimum {k : ℕ} (F : Fin k → E)
    (hF : Function.Injective F) (hmin : G.IsMinimumSignature)
    (hdeg : ∀ v, G.degree v ≤ 3) (hneg : ∀ i, G.negative (F i))
    (hloop : ∀ i, G.vertex (F i) false ≠ G.vertex (F i) true) :
    Function.Injective (fun i : Fin k × Bool => G.vertex (F i.1) i.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he := hF (G.negative_edges_do_not_share_vertex_of_minimum hmin hdeg
    (hneg i) (hneg j) (hloop i) (hloop j) h)
  subst j
  apply congrArg (fun d => (i,d))
  by_contra! hb
  cases b <;> cases c <;> exact (by first
    | exact hb rfl
    | exact hloop i h
    | exact hloop i h.symm)

/-- Absence of disjoint unbalanced circuits gives the unsigned weak-linkage
obstruction on the positive edges. This is the necessary direction of
the reduction used before importing the Lu–Luo–Zhang ordering theorem. -/
theorem no_positive_twoLinks_of_no_unbalanced_packing {k : ℕ}
    (F : Fin k → E) (hF : Function.Injective F)
    (hdeg : ∀ v, G.degree v ≤ 3) (hneg : ∀ i, G.negative (F i))
    (Pos : Finset E) (hpos : ∀ e ∈ Pos, ¬ G.negative e)
    (hNo : ¬ ∃ C D X Y,
      G.CircuitOn C X ∧ G.CircuitOn D Y ∧ ¬ G.BalancedOn C ∧ ¬ G.BalancedOn D ∧ Disjoint C D) :
    ¬ HasWeakTwoLinks G Pos (fun i : Fin k × Bool => G.vertex (F i.1) i.2) := by
  classical
  rintro ⟨i,j,hij,p,q,hp,hq,hpA,hqA,hd⟩
  obtain ⟨C,D,X,Y,hC,hD,hdCD,_⟩ := G.exists_disjoint_oddCircuits_of_positive_links hdeg
    (fun h => hij (hF h)) (hneg i) (hneg j) p q hp hq
    (fun e he => hpos e (hpA e he)) (fun e he => hpos e (hqA e he)) hd
  have heven (K : Finset E) (S : Finset V) (hK : G.CircuitOn K S) (v : V) :
      Even (G.subgraphDegree K v) := by
    by_cases hv : v ∈ S
    · rw [hK.degree v hv]
      decide
    · have hZero : G.subgraphDegree K v = 0 := by
        by_contra hNZ
        obtain ⟨⟨e,b⟩,hh⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hNZ)
        obtain ⟨hKprod,hvE⟩ := Finset.mem_filter.mp hh
        obtain ⟨hE, _⟩ := Finset.mem_product.mp hKprod
        obtain ⟨_,h₀,h₁⟩ := G.mem_edgesInside.mp (hK.inside hE)
        change G.vertex e b = v at hvE
        cases b
        · exact hv (hvE ▸ h₀)
        · exact hv (hvE ▸ h₁)
      rw [hZero]
      decide
  exact hNo ⟨C,D,X,Y,hC.1,hD.1,G.unbalanced_of_even_support_odd_neg C
    (heven C X hC.1) hC.2,G.unbalanced_of_even_support_odd_neg D (heven D Y hD.1) hD.2,hdCD⟩

end Flow8.SignedGraph
