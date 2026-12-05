import Flow8.DevosSeed.LLZLocalLinks
import Flow8.DevosSeed.LinkageSets

/-! LLZ Claim 6.4 first obtains two exterior routes ending at distinct
ports of one fiber. Set-to-set vertex Menger supplies them, and the
concrete lifts preserve all original edge identities. -/

namespace Flow8.DevosSeed.Linkage

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

/-- In a two-connected finite graph, sets of cardinality at least two
admit two disjoint routes, trimmed at both ends. -/
theorem TwoConnected.exists_two_set_links (h : TwoConnected H)
    (S T : Finset V) (hS : 2 ≤ S.card) (hT : 2 ≤ T.card) :
    Nonempty (SetLinkage H S T 2) := by
  rcases set_linkage_or_small_separator H S T 2 with hL | ⟨C,hC,hSep⟩
  · exact hL
  exfalso
  have hNS : ¬ S ⊆ C := fun hf => by have := Finset.card_le_card hf; omega
  have hNT : ¬ T ⊆ C := fun hf => by have := Finset.card_le_card hf; omega
  obtain ⟨u,hu,huN⟩ := Finset.not_subset.mp hNS
  obtain ⟨v,hv,hvN⟩ := Finset.not_subset.mp hNT
  have hSize : C.card = 0 ∨ C.card = 1 := by omega
  rcases hSize with h0 | h1
  · obtain ⟨p⟩ := h.connected u v
    obtain ⟨x,_,hx⟩ := hSep u hu v hv p
    rw [Finset.card_eq_zero.mp h0] at hx
    exact Finset.notMem_empty x hx
  · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨p,hp⟩ := h.avoidsOne c u v
      (fun eq => huN (Finset.mem_singleton.mpr eq))
      (fun eq => hvN (Finset.mem_singleton.mpr eq))
    obtain ⟨x,hx,hxC⟩ := hSep u hu v hv p
    exact hp (Finset.mem_singleton.mp hxC ▸ hx)

end Flow8.DevosSeed.Linkage

namespace Flow8.Remaining.Data.Walk

variable {V E : Type*} {ends : E → Bool → V}

/-- Every edge of a vertex-simple concrete walk is nonloop. -/
theorem endpoints_ne_of_vertex_simple {u v : V} (p : Walk ends u v)
    (hp : p.vertices.Nodup) {e : E} (he : e ∈ p.edges) : ends e false ≠ ends e true := by
  intro hEq
  induction p with
  | nil u => exact List.not_mem_nil he
  | cons f b t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hp
    rcases List.mem_cons.mp he with rfl | he
    · have hB : ends e (!b) = ends e b := by
        cases b
        · exact hEq.symm
        · exact hEq
      exact hn (hB ▸ t.start_mem_vertices)
    · exact ih ht he

end Flow8.Remaining.Data.Walk

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk
open Flow8.DevosSeed.Linkage

variable {V E W : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

omit [DecidableEq E] in
/-- Two specified exterior vertices have disjoint concrete routes to
distinct points of a nontrivial contraction fiber. The routes use no
edge internal to the fiber. -/
theorem exists_two_exterior_fiber_links
    {A R : Finset E} {owner : V → W} {x : W}
    (hc : G.SupportContraction A owner R)
    (hG : TwoConnected (G.underlyingOn (↑A : Set E)))
    {u v : V} (huv : u ≠ v) (hu : owner u ≠ x) (hv : owner v ≠ x)
    (hx : ∃ a b : OwnerFiber owner x, a ≠ b) :
    ∃ (a b : OwnerFiber owner x), a ≠ b ∧
    ∃ (p : G.ActualWalk u a.val) (q : G.ActualWalk v b.val),
      (∀ e ∈ p.edges, e ∈ A ∧ e ∉ G.fiberEdges hc x) ∧
      (∀ e ∈ q.edges, e ∈ A ∧ e ∉ G.fiberEdges hc x) ∧
      (∀ y ∈ p.vertices, owner y = x → y = a.val) ∧
      (∀ y ∈ q.vertices, owner y = x → y = b.val) ∧
      ∀ y ∈ p.vertices, y ∉ q.vertices := by
  classical
  let S : Finset V := {u,v}
  let X : Finset V := SupportContraction.pullbackShore owner ({x} : Finset W)
  have hX (w : V) : w ∈ X ↔ owner w = x := by simp [X]
  have hS : S.card = 2 := by simp [S,huv]
  have hXcard : 2 ≤ X.card := by
    obtain ⟨a,b,hab⟩ := hx
    have hAB : a.val ≠ b.val := fun eq => hab (Subtype.ext eq)
    have hSub : ({a.val,b.val} : Finset V) ⊆ X := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (hX _).mpr a.property
      · obtain rfl := Finset.mem_singleton.mp hw
        exact (hX _).mpr b.property
    have hh := Finset.card_le_card hSub
    simpa [hAB] using hh
  obtain ⟨L⟩ := hG.exists_two_set_links S X (by omega) hXcard
  have hSource : Function.Injective L.source := by
    intro i j eq
    by_contra hne
    exact L.disjoint i j hne _ (L.path i).start_mem_support (eq.symm ▸ (L.path j).start_mem_support)
  have hTarget : Function.Injective L.target := by
    intro i j eq
    by_contra hne
    exact L.disjoint i j hne _ (L.path i).end_mem_support (eq.symm ▸ (L.path j).end_mem_support)
  have hName (w : V) (hw : w ∈ S) : ∃ i, L.source i = w := by
    by_contra hNone
    have hNot (i : Fin 2) : L.source i ≠ w := fun he => hNone ⟨i,he⟩
    have hh := L.source_mem 0
    have hj := L.source_mem 1
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hw hh hj
    have hEq : L.source 0 = L.source 1 := by
      rcases hw with rfl | rfl
      · exact (hh.resolve_left (hNot 0)).trans (hj.resolve_left (hNot 1)).symm
      · exact (hh.resolve_right (hNot 0)).trans (hj.resolve_right (hNot 1)).symm
    exact (by decide : (0 : Fin 2) ≠ 1) (hSource hEq)
  obtain ⟨i,hi⟩ := hName u (by simp [S])
  obtain ⟨j,hj⟩ := hName v (by simp [S])
  have hij : i ≠ j := fun eq => huv (hi.symm.trans ((congrArg L.source eq).trans hj))
  let a : OwnerFiber owner x := ⟨L.target i,(hX _).mp (L.target_mem i)⟩
  let b : OwnerFiber owner x := ⟨L.target j,(hX _).mp (L.target_mem j)⟩
  have hTrace (l : Fin 2) : ∃ p : G.ActualWalk (L.source l) (L.target l),
      (∀ e ∈ p.edges, e ∈ A ∧ e ∉ G.fiberEdges hc x) ∧ p.vertices = (L.path l).support := by
    obtain ⟨p,hpV,_,hpA⟩ := G.exists_lift_supported_walk A (L.path l)
    refine ⟨p,fun e he => ⟨hpA e he,?_⟩,hpV⟩
    intro hInt
    have hAt (c : Bool) : G.vertex e c = L.target l :=
      L.target_only l _ (hpV ▸ p.end_mem_vertices_of_edge he c)
        ((hX _).mpr (G.own_fiber_edge hInt c))
    exact p.endpoints_ne_of_vertex_simple (hpV.symm ▸ (L.isPath l).support_nodup) he
      ((hAt false).trans (hAt true).symm)
  obtain ⟨p,hpE,hpV⟩ := hTrace i
  obtain ⟨q,hqE,hqV⟩ := hTrace j
  refine ⟨a,b,fun e => hij (hTarget (congrArg Subtype.val e)),p.cast hi rfl,q.cast hj rfl,?_,?_,?_,?_,?_⟩
  · simpa only [edges_cast] using hpE
  · simpa only [edges_cast] using hqE
  · intro y hy h
    exact L.target_only i y (hpV ▸ (vertices_cast p hi rfl ▸ hy)) ((hX _).mpr h)
  · intro y hy h
    exact L.target_only j y (hqV ▸ (vertices_cast q hj rfl ▸ hy)) ((hX _).mpr h)
  · intro y hy hy'
    exact L.disjoint i j hij y (hpV ▸ (vertices_cast p hi rfl ▸ hy))
      (hqV ▸ (vertices_cast q hj rfl ▸ hy'))

/-- A walk from outside a shore that hits the shore only at its
destination enters via a concrete cut edge incident with that terminal. -/
theorem exists_entering_edge_of_exterior_walk {A : Finset E} {X : Finset V} {u v : V}
    (p : G.ActualWalk u v) (hp : ∀ e ∈ p.edges, e ∈ A)
    (hu : u ∉ X) (hv : v ∈ X)
    (hOnly : ∀ y ∈ p.vertices, y ∈ X → y = v) :
    ∃ e ∈ p.edges, e ∈ G.boundaryOn A X ∧
      ∃ b : Bool, G.vertex e b = v ∧ G.vertex e (!b) ∉ X := by
  obtain ⟨e,he,b,hOut,hIn⟩ := p.findsCrossing (fun w => w ∈ X) hu hv
  refine ⟨e,he,G.mem_boundaryOn.mpr ⟨hp e he,?_⟩,
    !b,hOnly _ (p.end_mem_vertices_of_edge he (!b)) hIn,?_⟩
  · cases b <;> simp_all
  · simpa using hOut

/-- LLZ (6.4.1). A locally forbidden pairing inside the fiber follows
from the two exposed global terminal pairs and their exterior links. -/
theorem no_local_two_arm_linkage
    {A R : Finset E} {owner : V → W} {x : W} {k : ℕ} {T : PairTerminals V k}
    (hc : G.SupportContraction A owner R) (hn : ¬ HasWeakTwoLinks G A T)
    {i j : Fin k} (hij : i ≠ j) {a b : V}
    (p₀ : G.ActualWalk (T (i,true)) a) (q₀ : G.ActualWalk (T (j,true)) b)
    (hp₀ : ∀ e ∈ p₀.edges, e ∈ A ∧ e ∉ G.fiberEdges hc x)
    (hq₀ : ∀ e ∈ q₀.edges, e ∈ A ∧ e ∉ G.fiberEdges hc x)
    (hExt : ∀ e ∈ p₀.edges, e ∉ q₀.edges)
    (p : G.ActualWalk (T (i,false)) a) (q : G.ActualWalk (T (j,false)) b)
    (hp : ∀ e ∈ p.edges, e ∈ G.fiberEdges hc x)
    (hq : ∀ e ∈ q.edges, e ∈ G.fiberEdges hc x)
    (hInt : ∀ e ∈ p.edges, e ∉ q.edges) : False := by
  let P := p.append p₀.reverse
  let Q := q.append q₀.reverse
  have hL : G.fiberEdges hc x ⊆ A := fun e he => ((G.mem_fiberEdges hc x e).mp he).1
  have hpS : ∀ e ∈ P.edges, e ∈ A := by
    intro e he
    simp only [P,edges_append,edges_reverse,List.mem_append,List.mem_reverse] at he
    exact he.elim (fun h => hL (hp e h)) (fun h => (hp₀ e h).1)
  have hqS : ∀ e ∈ Q.edges, e ∈ A := by
    intro e he
    simp only [Q,edges_append,edges_reverse,List.mem_append,List.mem_reverse] at he
    exact he.elim (fun h => hL (hq e h)) (fun h => (hq₀ e h).1)
  apply hn (weakLinks_of_disjoint_walks G hij P Q hpS hqS ?_)
  intro e he he'
  simp only [P,edges_append,edges_reverse,List.mem_append,List.mem_reverse] at he
  simp only [Q,edges_append,edges_reverse,List.mem_append,List.mem_reverse] at he'
  rcases he with he | he <;> rcases he' with he' | he'
  · exact hInt e he he'
  · exact (hq₀ e he').2 (hp e he)
  · exact (hp₀ e he).2 (hq e he')
  · exact hExt e he he'

end Flow8.DevosSeed.LinkageObstruction
