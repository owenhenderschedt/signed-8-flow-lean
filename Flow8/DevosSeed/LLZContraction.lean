import Flow8.DevosSeed.LLZInput
import Flow8.DevosSeed.ContractReachability
import Flow8.DevosSeed.ConcreteSplice

/-! Connected-fiber contractions for the multigraph form of the weak
two-linkage obstruction. The lift records both original edge identities
and the quotient vertices through which each lifted edge passes. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk

variable {V E W U : Type*} (G : SignedGraph V E)

/-- All removed edges are internal to their owner fiber, and the removed
edges connect each fiber. Retained edges keep their original identity. -/
structure SupportContraction (A : Finset E) (owner : V → W)
    (retained : Finset E) : Prop where
  retained_subset : retained ⊆ A
  deletedInternal : ∀ e ∈ A, e ∉ retained →
    owner (G.vertex e false) = owner (G.vertex e true)
  connectedFiber : ∀ u v, owner u = owner v →
    ∃ p : G.ActualWalk u v, ∀ e ∈ p.edges, e ∈ A ∧ e ∉ retained

theorem OrderedPairMinor.supportContraction {A : Finset E} {k : ℕ}
    {T : PairTerminals V k} (M : OrderedPairMinor G A T) :
    G.SupportContraction A M.owner M.retained :=
  ⟨M.retainedSub,M.deletedInternal,M.connectedFiber⟩

namespace SupportContraction

variable {G} {A R : Finset E} {owner : V → W}

theorem fiber_walk_footprint (h : G.SupportContraction A owner R)
    {u v : V} (p : G.ActualWalk u v) (hp : ∀ e ∈ p.edges, e ∈ A ∧ e ∉ R) :
    ∀ x ∈ p.vertices, owner x = owner u := by
  induction p with
  | nil u => simp [vertices]
  | cons e b t ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · rfl
      · have he := hp e List.mem_cons_self
        have hEnds := h.deletedInternal e he.1 he.2
        have hStep : owner (G.vertex e (!b)) = owner (G.vertex e b) := by
          cases b
          · exact hEnds.symm
          · exact hEnds
        exact (ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)) x ht).trans hStep

/-- Lift a concrete quotient walk with chosen original endpoints. Each
lifted edge either was deleted or is exactly one of the displayed
quotient edges; its two endpoint fibers occur on the quotient walk. -/
theorem exists_lift_walk (h : G.SupportContraction A owner R)
    {x y : W} (p : (quotientBy G owner R).ActualWalk x y) (u v : V)
    (hu : owner u = x) (hv : owner v = y) :
    ∃ q : G.ActualWalk u v, ∀ e ∈ q.edges,
      (e ∈ A ∧ e ∉ R ∨ ∃ d ∈ p.edges, d.val = e) ∧
      ∀ i, owner (G.vertex e i) ∈ p.vertices := by
  induction p generalizing u v with
  | nil x =>
      obtain ⟨q,hq⟩ := h.connectedFiber u v (hu.trans hv.symm)
      refine ⟨q,fun e he => ⟨Or.inl (hq e he),?_⟩⟩
      intro i
      simpa [vertices,← hu] using h.fiber_walk_footprint q hq _ (q.end_mem_vertices_of_edge he i)
  | @cons d b y p ih =>
      let a := G.vertex d.val b
      let c := G.vertex d.val (!b)
      obtain ⟨q,hq⟩ := h.connectedFiber u a hu
      obtain ⟨r,hr⟩ := ih c v rfl hv
      let tail : G.ActualWalk a v := .cons d.val b r
      refine ⟨q.append tail,?_⟩
      intro e he
      rw [edges_append] at he
      rcases List.mem_append.mp he with hqE | ht
      · refine ⟨Or.inl (hq e hqE),?_⟩
        intro i
        exact List.mem_cons.mpr (Or.inl
          ((h.fiber_walk_footprint q hq _ (q.end_mem_vertices_of_edge hqE i)).trans hu))
      · rcases List.mem_cons.mp ht with rfl | hrE
        · refine ⟨Or.inr ⟨d,List.mem_cons_self,rfl⟩,?_⟩
          intro i
          exact ((.cons d b p) : (quotientBy G owner R).ActualWalk _ _).end_mem_vertices_of_edge List.mem_cons_self i
        · obtain ⟨hE,hFoot⟩ := hr e hrE
          refine ⟨hE.imp id ?_, fun i => List.mem_cons_of_mem _ (hFoot i)⟩
          rintro ⟨f,hf,hEq⟩
          exact ⟨f,List.mem_cons_of_mem _ hf,hEq⟩

/-- The flattened edge support of two successive contractions. -/
def flattenRetained {R : Finset E} (S : Finset (↥R)) : Finset E :=
  S.map (Function.Embedding.subtype _)

@[simp] theorem mem_flattenRetained {R : Finset E} (S : Finset (↥R)) (e : E) :
    e ∈ flattenRetained S ↔ ∃ d ∈ S, d.val = e := by simp [flattenRetained]

/-- Contracting twice is a connected-fiber contraction on original IDs. -/
theorem compose (h : G.SupportContraction A owner R) (next : W → U)
    {B S : Finset (↥R)} (hB : B = Finset.univ)
    (g : (quotientBy G owner R).SupportContraction B next S) :
    G.SupportContraction A (next ∘ owner) (flattenRetained S) := by
  subst B
  classical
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨d,_,rfl⟩ := (mem_flattenRetained _ _).mp he
    exact h.retained_subset d.property
  · intro e he hDel
    by_cases heR : e ∈ R
    · let d : ↥R := ⟨e,heR⟩
      have hdS : d ∉ S := fun hd => hDel ((mem_flattenRetained _ _).mpr ⟨d,hd,rfl⟩)
      exact g.deletedInternal d (Finset.mem_univ _) hdS
    · exact congrArg next (h.deletedInternal e he heR)
  · intro u v huv
    obtain ⟨p,hp⟩ := g.connectedFiber (owner u) (owner v) huv
    obtain ⟨q,hq⟩ := h.exists_lift_walk p u v rfl rfl
    refine ⟨q,?_⟩
    intro e he
    rcases (hq e he).1 with ⟨heA,hn⟩ | ⟨d,hd,rfl⟩
    · exact ⟨heA,fun hIn => by
        obtain ⟨d,_,rfl⟩ := (mem_flattenRetained _ _).mp hIn
        exact hn d.property⟩
    · refine ⟨h.retained_subset d.property,?_⟩
      intro hdIn
      obtain ⟨f,hf,hEq⟩ := (mem_flattenRetained _ _).mp hdIn
      exact (hp d hd).2 ((Subtype.ext hEq : f = d) ▸ hf)

/-- The original vertex shore of a quotient cut. -/
noncomputable def pullbackShore [Fintype V] (owner : V → W) (X : Finset W) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => owner v ∈ X)

@[simp] theorem mem_pullbackShore [Fintype V] (owner : V → W) (X : Finset W) (v : V) :
    v ∈ pullbackShore owner X ↔ owner v ∈ X := by
  classical
  simp [pullbackShore]

/-- A quotient edge cut is literally the same edge cut on the inverse
image of its shore, including the multiplicity of parallel edges. -/
theorem flatten_boundary [Fintype V] [DecidableEq V] [DecidableEq W]
    (h : G.SupportContraction A owner R) (X : Finset W) :
    flattenRetained ((quotientBy G owner R).boundary (E := ↥R) X) =
      G.boundaryOn A (pullbackShore owner X) := by
  classical
  ext e
  rw [mem_flattenRetained, mem_boundaryOn]
  simp only [mem_pullbackShore]
  constructor
  · rintro ⟨d,hd,rfl⟩
    refine ⟨h.retained_subset d.property,?_⟩
    simpa [SignedGraph.boundary, quotientBy] using hd
  · rintro ⟨he,hEnds⟩
    have heR : e ∈ R := by
      by_contra hDel
      exact hEnds (congrArg (fun w => w ∈ X) (h.deletedInternal e he hDel))
    refine ⟨⟨e,heR⟩,?_,rfl⟩
    simpa [SignedGraph.boundary, quotientBy] using hEnds

/-- In particular, contraction preserves the number of edges in any
cut when the original shore is taken to be a union of fibers. -/
theorem card_boundary_pullback [Fintype V] [DecidableEq V] [DecidableEq W]
    (h : G.SupportContraction A owner R) (X : Finset W) :
    ((quotientBy G owner R).boundary X).card =
      (G.boundaryOn A (pullbackShore owner X)).card := by
  rw [← h.flatten_boundary X,flattenRetained,Finset.card_map]

end SupportContraction
end Flow8.SignedGraph

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

variable {V E W : Type*} (G : SignedGraph V E)

/-- The route pairs used by LLZ's minimal contraction have disjoint
vertex sets, even before degree two is known for the two extra terminals. -/
def HasVertexDisjointTwoLinks (A : Finset E) {k : ℕ}
    (T : PairTerminals V k) : Prop :=
  ∃ i j : Fin k, i ≠ j ∧
    ∃ (p : G.ActualWalk (T (i, false)) (T (i, true)))
      (q : G.ActualWalk (T (j, false)) (T (j, true))),
      (∀ e ∈ p.edges, e ∈ A) ∧ (∀ e ∈ q.edges, e ∈ A) ∧
      ∀ v ∈ p.vertices, v ∉ q.vertices

/-- LLZ Claim 6.2, with the actual retained edge IDs recorded. No
subcubic or distinct-terminal assumptions on the quotient are needed. -/
theorem SupportContraction.weakLinks_of_vertexDisjointTwoLinks
    [Fintype V] [DecidableEq V] [DecidableEq E]
    {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) {k : ℕ} {T : PairTerminals V k}
    {B : Finset (↥R)}
    (hLinks : HasVertexDisjointTwoLinks (quotientBy G owner R) B (owner ∘ T)) :
    HasWeakTwoLinks G A T := by
  classical
  obtain ⟨i,j,hij,p,q,_,_,hDis⟩ := hLinks
  obtain ⟨p',hp⟩ := h.exists_lift_walk p (T (i,false)) (T (i,true)) rfl rfl
  obtain ⟨q',hq⟩ := h.exists_lift_walk q (T (j,false)) (T (j,true)) rfl rfl
  have hpA : p'.edges.toFinset ⊆ A := by
    intro e he
    rcases (hp e (List.mem_toFinset.mp he)).1 with hDel | ⟨d,_,rfl⟩
    · exact hDel.1
    · exact h.retained_subset d.property
  have hqA : q'.edges.toFinset ⊆ A := by
    intro e he
    rcases (hq e (List.mem_toFinset.mp he)).1 with hDel | ⟨d,_,rfl⟩
    · exact hDel.1
    · exact h.retained_subset d.property
  have hEdges : ∀ e ∈ p'.edges, e ∉ q'.edges := by
    intro e heP heQ
    exact hDis (owner (G.vertex e false)) ((hp e heP).2 false) ((hq e heQ).2 false)
  obtain ⟨pp,_,hppD,hpp⟩ := G.exists_actual_path_of_reachable p'.edges.toFinset
    (G.reachable_of_actualWalk _ p' (fun e he => List.mem_toFinset.mpr he))
  obtain ⟨qq,_,hqqD,hqq⟩ := G.exists_actual_path_of_reachable q'.edges.toFinset
    (G.reachable_of_actualWalk _ q' (fun e he => List.mem_toFinset.mpr he))
  exact ⟨i,j,hij,pp,qq,hppD,hqqD,
    fun e he => hpA (hpp e he), fun e he => hqA (hqq e he),
    fun e he hQ => hEdges e (List.mem_toFinset.mp (hpp e he)) (List.mem_toFinset.mp (hqq e hQ))⟩

/-- In a subcubic multigraph with all marked terminals of degree at
most two, weak two-links become vertex-disjoint after path simplification.
Shared internal vertices need four ends, and a shared terminal needs three. -/
theorem vertexDisjointTwoLinks_of_weakLinks
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {A : Finset E} {k : ℕ} {T : PairTerminals V k}
    (hT : Function.Injective T) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hTD : ∀ a, G.subgraphDegree A (T a) ≤ 2)
    (hLinks : HasWeakTwoLinks G A T) : HasVertexDisjointTwoLinks G A T := by
  classical
  obtain ⟨i,j,hij,p,q,_,_,hpA,hqA,hDis⟩ := hLinks
  obtain ⟨pp,hppV,hppD,hpp⟩ := G.exists_actual_path_of_reachable p.edges.toFinset
    (G.reachable_of_actualWalk _ p (fun e he => List.mem_toFinset.mpr he))
  obtain ⟨qq,hqqV,hqqD,hqq⟩ := G.exists_actual_path_of_reachable q.edges.toFinset
    (G.reachable_of_actualWalk _ q (fun e he => List.mem_toFinset.mpr he))
  refine ⟨i,j,hij,pp,qq,fun e he => hpA e (List.mem_toFinset.mp (hpp e he)),
    fun e he => hqA e (List.mem_toFinset.mp (hqq e he)),?_⟩
  intro v hvP hvQ
  have hED : Disjoint pp.edges.toFinset qq.edges.toFinset := by
    refine Finset.disjoint_left.mpr fun e eP eQ => ?_
    exact hDis e (List.mem_toFinset.mp (hpp e (List.mem_toFinset.mp eP)))
      (List.mem_toFinset.mp (hqq e (List.mem_toFinset.mp eQ)))
  have hMP : pp.edges.toFinset ⊆ A :=
    fun e he => hpA e (List.mem_toFinset.mp (hpp e (List.mem_toFinset.mp he)))
  have hMQ : qq.edges.toFinset ⊆ A :=
    fun e he => hqA e (List.mem_toFinset.mp (hqq e (List.mem_toFinset.mp he)))
  have hLe := G.subgraphDegree_mono_structure (Finset.union_subset hMP hMQ) v
  rw [G.subgraphDegree_union hED] at hLe
  let endpoint (l : Fin k) : ℕ := (if T (l,false) = v then 1 else 0) +
    (if T (l,true) = v then 1 else 0)
  have hP : G.subgraphDegree pp.edges.toFinset v + endpoint i = 2 := by
    simpa [endpoint, Nat.add_assoc, hvP] using G.actual_path_degree pp hppV hppD v
  have hQ : G.subgraphDegree qq.edges.toFinset v + endpoint j = 2 := by
    simpa [endpoint, Nat.add_assoc, hvQ] using G.actual_path_degree qq hqqV hqqD v
  have hUnique {a b : Fin k × Bool} (ha : T a = v) (hb : T b = v) : a = b :=
    hT (ha.trans hb.symm)
  have hEach (l : Fin k) : endpoint l ≤ 1 := by
    by_cases h0 : T (l,false) = v
    · have h1 : T (l,true) ≠ v := fun h1 =>
        Bool.noConfusion (congrArg Prod.snd (hUnique h0 h1))
      simp [endpoint,h0,h1]
    · by_cases h1 : T (l,true) = v <;> simp [endpoint,h0,h1]
  have hTotal : endpoint i + endpoint j ≤ 1 := by
    by_cases hi : ∃ b : Bool, T (i,b) = v
    · obtain ⟨b,hb⟩ := hi
      have hNot (c : Bool) : T (j,c) ≠ v := fun hc =>
        hij (congrArg Prod.fst (hUnique hb hc))
      have hZ : endpoint j = 0 := by simp [endpoint,hNot]
      simpa [hZ] using hEach i
    · have hNot (c : Bool) : T (i,c) ≠ v := fun hc => hi ⟨c,hc⟩
      have hZ : endpoint i = 0 := by simp [endpoint,hNot]
      simpa [hZ] using hEach j
  by_cases hTerm : ∃ a, T a = v
  · obtain ⟨a,ha⟩ := hTerm
    have hn := hTD a
    rw [ha] at hn
    omega
  · have hNot (l : Fin k) (c : Bool) : T (l,c) ≠ v := fun h => hTerm ⟨(l,c),h⟩
    have hZ (l : Fin k) : endpoint l = 0 := by simp [endpoint,hNot]
    have hn := hD v
    have hi := hZ i
    have hj := hZ j
    omega

end Flow8.DevosSeed.LinkageObstruction
