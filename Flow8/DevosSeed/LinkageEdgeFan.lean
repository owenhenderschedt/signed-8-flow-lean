import Flow8.DevosSeed.LinkageEdges
import Flow8.DevosSeed.ClaimFiveArcs
import Flow8.DevosSeed.ConcreteSplice

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Three disjoint concrete edge connections between disjoint shores in
a selected 3-edge-connected graph. -/
theorem exists_three_edge_links {W S T : Finset V} {A : Finset E}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 3 ≤ (G.boundaryOn A X).card)
    (hS : S ⊆ W) (hT : T ⊆ W) (hSn : S.Nonempty) (hTn : T.Nonempty)
    (hDis : Disjoint S T) : Nonempty (G.EdgeLinkage A S T 3) := by
  classical
  rcases G.edgeLinkage_or_small_separator A S T hDis 3 with hL | ⟨C,hC,hSep⟩
  · exact hL
  · exfalso
    obtain ⟨s,hs⟩ := hSn
    obtain ⟨t,ht⟩ := hTn
    let B := A \ C
    let H := G.underlyingOn (↑B : Set E)
    let X := W.filter fun v => H.Reachable s v
    have hX (v : V) : v ∈ X ↔ v ∈ W ∧ H.Reachable s v := by simp [X]
    have hsX : s ∈ X := (hX s).mpr ⟨hS hs,.refl _⟩
    have htX : t ∉ X := fun h => hSep s hs t ht ((hX t).mp h).2
    have hsCut : X ⊂ W := Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr
      ⟨t,hT ht,htX⟩
    have hBound : G.boundaryOn A X ⊆ C := by
      intro e he
      obtain ⟨heA,hNo⟩ := G.mem_boundaryOn.mp he
      by_contra hn
      have heB : e ∈ B := Finset.mem_sdiff.mpr ⟨heA,hn⟩
      apply hNo
      apply propext
      constructor
      · intro h
        exact (hX _).mpr ⟨hEnds e heA true,
          ((hX _).mp h).2.trans (G.reachable_step_of_mem B e heB false)⟩
      · intro h
        exact (hX _).mpr ⟨hEnds e heA false,
          ((hX _).mp h).2.trans (G.reachable_step_of_mem B e heB true)⟩
    have hLower := hCut X hsCut ⟨s,hsX⟩
    have hUpper := Finset.card_le_card hBound
    omega

/-- An edge connection can be trimmed to meet the source and target
shores only at the endpoints, without introducing any new edge. -/
theorem trim_edge_link {S T : Finset V} {u v : V} (p : G.ActualWalk u v)
    (hp : p.vertices.Nodup) (hu : u ∈ S) (hv : v ∈ T) :
    ∃ (s t : V) (q : G.ActualWalk s t), s ∈ S ∧ t ∈ T ∧
      q.vertices.Nodup ∧ q.edges.Nodup ∧
      (∀ e ∈ q.edges, e ∈ p.edges) ∧
      (∀ w ∈ q.vertices, w ∈ S → w = s) ∧
      (∀ w ∈ q.vertices, w ∈ T → w = t) := by
  obtain ⟨t,l,r,ht,hSplit,hl,_,_,hFirstT,_⟩ :=
    p.exists_split_first (· ∈ T) ⟨v,p.end_mem_vertices,hv⟩
  have hlV := hl.nodup hp
  have huL : u ∈ l.reverse.vertices := by simpa using l.start_mem_vertices
  obtain ⟨s,m,n,hs,hSplit',hm,_,_,hFirstS,_⟩ :=
    l.reverse.exists_split_first (· ∈ S) ⟨u,huL,hu⟩
  have hmV : m.vertices.Nodup := hm.nodup (by simp [hlV])
  let q := m.reverse
  have hqV : q.vertices.Nodup := by simp [q,hmV]
  refine ⟨s,t,q,hs,ht,hqV,q.edges_nodup_of_vertices_nodup hqV,?_,?_,?_⟩
  · intro e he
    have he₁ : e ∈ m.edges := by simpa [q] using he
    have he₂ : e ∈ l.reverse.edges := by
      rw [hSplit']
      exact List.mem_append_left _ he₁
    have he₃ : e ∈ l.edges := by simpa using he₂
    rw [hSplit]
    exact List.mem_append_left _ he₃
  · intro w hw hwS
    exact hFirstS w (by simpa [q] using hw) hwS
  · intro w hw hwT
    exact hFirstT w (by
      have hm' : w ∈ m.vertices := by simpa [q] using hw
      simpa using hm.subset hm') hwT

/-- A family of trimmed, edge-disjoint connections between two shores. -/
structure TrimmedEdgeLinkage (A : Finset E) (S T : Finset V) (k : ℕ) where
  links : G.EdgeLinkage A S T k
  source_only : ∀ i v, v ∈ (links.path i).vertices → v ∈ S → v = links.source i
  target_only : ∀ i v, v ∈ (links.path i).vertices → v ∈ T → v = links.target i

theorem EdgeLinkage.trim {A : Finset E} {S T : Finset V} {k : ℕ} (L : G.EdgeLinkage A S T k) :
    Nonempty (G.TrimmedEdgeLinkage A S T k) := by
  have hm (i : Fin k) := G.trim_edge_link (L.path i) (L.path_simple i) (L.source_mem i) (L.target_mem i)
  choose s t p hs ht hpv hpe hsub hap hbp using hm
  refine ⟨⟨⟨s,t,p,hs,ht,hpv,hpe,?_,?_⟩,hap,hbp⟩⟩
  · exact fun i e he => L.path_in i e (hsub i e he)
  · exact fun i j hn e he he' => L.disjoint i j hn e (hsub i e he) (hsub j e he')

end Flow8.SignedGraph
