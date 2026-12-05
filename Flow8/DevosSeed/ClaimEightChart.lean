import Flow8.DevosSeed.ClaimEightBoxes
import Flow8.DevosSeed.ConcreteSplice

/-! Lifting four-circuits of the K₂,₃ chart while allowing a separately
prescribed path inside each of the four boxes. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.Linkage
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

structure PathOn (B : Finset E) (X : Finset V) (u v : V) where
  walk : G.ActualWalk u v
  nodup : walk.vertices.Nodup
  support : ∀ e ∈ walk.edges, e ∈ B
  confined : ∀ x ∈ walk.vertices, x ∈ X

namespace PathOn

variable {G} {B : Finset E} {X Y : Finset V} {a b c d : V}

def nil (ha : a ∈ X) (hab : a = b) : G.PathOn B X a b where
  walk := (Flow8.Remaining.Data.Walk.nil (ends := G.vertex) a).cast rfl hab
  nodup := by simp [vertices]
  support := by simp [edges]
  confined := by simpa [vertices] using ha

@[simp] theorem edges_nil (ha : a ∈ X) (hab : a = b) :
    (nil (G := G) (B := B) ha hab).walk.edges = [] := by simp [nil,edges]

noncomputable def reverse (p : G.PathOn B X a b) : G.PathOn B X b a :=
  ⟨p.walk.reverse,by simpa using p.nodup,
    fun e he => p.support e (by simpa using he),
    fun x hx => p.confined x (by simpa using hx)⟩

/-- Take a concrete step between two disjoint supported paths. -/
noncomputable def bridge (p : G.PathOn B X a b) (q : G.PathOn B Y c d)
    (hXY : Disjoint X Y) {e : E} (he : e ∈ B) (j : Bool)
    (hb : G.vertex e j = b) (hc : G.vertex e (!j) = c) :
    G.PathOn B (X ∪ Y) a d := by
  let s : G.ActualWalk b c := ((Flow8.Remaining.Data.Walk.cons e j (.nil _))).cast hb hc
  have hs (v : V) : v ∈ s.vertices ↔ v = b ∨ v = c := by
    simp [s,Flow8.Remaining.Data.Walk.vertices,hb,hc]
  have hn : b ≠ c := fun h => Finset.disjoint_left.mp hXY
    (p.confined b p.walk.end_mem_vertices) (h.symm ▸ q.confined c q.walk.start_mem_vertices)
  have hsV : s.vertices.Nodup := by simp [s,Flow8.Remaining.Data.Walk.vertices,hb,hc,hn]
  have hP : (p.walk.append s).vertices.Nodup := by
    apply p.walk.append_vertices_nodup s p.nodup hsV
    intro x hp hs'
    apply ((hs x).mp hs').resolve_right
    intro h
    exact Finset.disjoint_left.mp hXY (p.confined x hp) (h.symm ▸ q.confined c q.walk.start_mem_vertices)
  refine ⟨(p.walk.append s).append q.walk,?_,?_,?_⟩
  · apply (p.walk.append s).append_vertices_nodup q.walk hP q.nodup
    intro x hx hq
    rcases (mem_vertices_append _ _ _).mp hx with hp | hh
    · exact (Finset.disjoint_left.mp hXY (p.confined x hp) (q.confined x hq)).elim
    · exact ((hs x).mp hh).resolve_left
        (fun h => Finset.disjoint_left.mp hXY (h.symm ▸ p.confined b p.walk.end_mem_vertices) (q.confined x hq))
  · intro f hf
    simp only [edges_append,List.mem_append,s,edges_cast,edges,List.mem_singleton] at hf
    rcases hf with (hp | rfl) | hq
    · exact p.support f hp
    · exact he
    · exact q.support f hq
  · intro x hx
    rcases (mem_vertices_append _ _ _).mp hx with hsp | hq
    · rcases (mem_vertices_append _ _ _).mp hsp with hp | hs'
      · exact Finset.mem_union_left _ (p.confined x hp)
      · rcases (hs x).mp hs' with rfl | rfl
        · exact Finset.mem_union_left _ (p.confined _ p.walk.end_mem_vertices)
        · exact Finset.mem_union_right _ (q.confined _ q.walk.start_mem_vertices)
    · exact Finset.mem_union_right _ (q.confined x hq)

theorem mem_vertices_bridge (p : G.PathOn B X a b) (q : G.PathOn B Y c d)
    (hXY : Disjoint X Y) {e : E} (he : e ∈ B) (j : Bool)
    (hb : G.vertex e j = b) (hc : G.vertex e (!j) = c) (x : V) :
    x ∈ (p.bridge q hXY he j hb hc).walk.vertices ↔
      x ∈ p.walk.vertices ∨ x ∈ q.walk.vertices := by
  change x ∈ ((p.walk.append (((Flow8.Remaining.Data.Walk.cons e j (.nil _))).cast hb hc)).append q.walk).vertices ↔ _
  simp only [mem_vertices_append,vertices_cast,vertices,List.mem_cons,hb,hc]
  have h1 : x = b → x ∈ p.walk.vertices := fun h => h.symm ▸ p.walk.end_mem_vertices
  have h2 : x = c → x ∈ q.walk.vertices := fun h => h.symm ▸ q.walk.start_mem_vertices
  tauto

theorem edges_bridge (p : G.PathOn B X a b) (q : G.PathOn B Y c d)
    (hXY : Disjoint X Y) {e : E} (he : e ∈ B) (j : Bool)
    (hb : G.vertex e j = b) (hc : G.vertex e (!j) = c) :
    (p.bridge q hXY he j hb hc).walk.edges = (p.walk.edges ++ [e]) ++ q.walk.edges := by
  change ((p.walk.append (((Flow8.Remaining.Data.Walk.cons e j (.nil _))).cast hb hc)).append q.walk).edges = _
  simp [edges]

theorem exists_of_connected (G : SignedGraph V E) {B : Finset E} {X : Finset V}
    (h : G.ConnectedOn (G.edgesInside B X) X) {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    Nonempty (G.PathOn B X u v) := by
  classical
  let R := G.underlyingOn (↑(G.edgesInside B X) : Set E)
  let incl : R.induce (↑X : Set V) →g R := ⟨Subtype.val,id⟩
  obtain ⟨w,hw⟩ := (h.preconnected ⟨u,hu⟩ ⟨v,hv⟩).exists_isPath
  obtain ⟨p,hpv,_,hp⟩ := G.exists_lift_supported_walk (G.edgesInside B X) (w.map incl)
  refine ⟨⟨p,hpv ▸ (hw.map Subtype.val_injective).support_nodup,
    fun e he => (G.mem_edgesInside.mp (hp e he)).1, ?_⟩⟩
  intro x hx
  rw [hpv, SimpleGraph.Walk.support_map] at hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  exact z.property

end PathOn

theorem circuitOn_insert_closing_oriented (e : E) (b : Bool)
    (p : G.ActualWalk (G.vertex e b) (G.vertex e (!b)))
    (hp : p.vertices.Nodup) (he : e ∉ p.edges) :
    G.CircuitOn (insert e p.edges.toFinset) p.vertices.toFinset := by
  cases b
  · exact G.circuitOn_insert_closing e p hp (p.edges_nodup_of_vertices_nodup hp) he
  · let q : G.ActualWalk (G.vertex e false) (G.vertex e true) := p.reverse
    have hqv : q.vertices = p.vertices.reverse := vertices_reverse p
    have hqe' : q.edges = p.edges.reverse := edges_reverse p
    have hqV : q.vertices.Nodup := by rw [hqv,List.nodup_reverse]; exact hp
    have hqe : e ∉ q.edges := by rw [hqe',List.mem_reverse]; exact he
    have hC := G.circuitOn_insert_closing e q hqV (q.edges_nodup_of_vertices_nodup hqV) hqe
    simpa only [hqv,hqe',List.toFinset_reverse] using hC

namespace K23On

variable {G} {B : Finset E} {X : Finset V}

/-- Any four chosen internal paths along a rectangular chart give a
circuit with precisely their chosen vertices. The path endpoints in
any one box may coincide. -/
theorem circuit_four_paths (H : G.K23On B X) {j k : Fin 3} (hjk : j ≠ k)
    (l : G.PathOn B (H.shore (.inl false)) (H.leftPort false k) (H.leftPort false j))
    (rj : G.PathOn B (H.shore (.inr j)) (H.rightPort false j) (H.rightPort true j))
    (r : G.PathOn B (H.shore (.inl true)) (H.leftPort true j) (H.leftPort true k))
    (rk : G.PathOn B (H.shore (.inr k)) (H.rightPort true k) (H.rightPort false k)) :
    ∃ C Y, C ⊆ B ∧ G.CircuitOn C Y ∧
      (∀ v, v ∈ Y ↔ v ∈ l.walk.vertices ∨ v ∈ rj.walk.vertices ∨
        v ∈ r.walk.vertices ∨ v ∈ rk.walk.vertices) ∧
      C.card = 4 + l.walk.edges.length + rj.walk.edges.length + r.walk.edges.length + rk.walk.edges.length ∧
      H.link false j ∈ C ∧ H.link true j ∈ C ∧ H.link true k ∈ C ∧ H.link false k ∈ C := by
  classical
  let p := l.bridge rj (H.disjoint_shores (by simp)) (H.link_mem false j) (H.bit false j) rfl rfl
  let q := p.bridge r (Finset.disjoint_union_left.mpr
      ⟨H.disjoint_shores (by simp),H.disjoint_shores (by simp)⟩)
    (H.link_mem true j) (!(H.bit true j)) rfl (by simp [leftPort])
  let w := q.bridge rk (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨H.disjoint_shores (by simp),
        H.disjoint_shores (by simpa using hjk)⟩,H.disjoint_shores (by simp)⟩)
    (H.link_mem true k) (H.bit true k) rfl rfl
  let f := H.link false k
  have hPorts : w.walk.edges = (((l.walk.edges ++ [H.link false j]) ++ rj.walk.edges ++ [H.link true j]) ++
      r.walk.edges ++ [H.link true k]) ++ rk.walk.edges := by
    simp only [w,q,p,PathOn.edges_bridge]
  have hV (v : V) : v ∈ w.walk.vertices ↔ v ∈ l.walk.vertices ∨
      v ∈ rj.walk.vertices ∨ v ∈ r.walk.vertices ∨ v ∈ rk.walk.vertices := by
    simp [w,q,p,PathOn.mem_vertices_bridge,or_assoc]
  have hNo (v : Box) {a b : V} (p : G.PathOn B (H.shore v) a b) : f ∉ p.walk.edges := by
    intro h
    have hL := (H.mem_shore.mp (p.confined _ (p.walk.end_mem_vertices_of_edge h (H.bit false k)))).2
    have hR := (H.mem_shore.mp (p.confined _ (p.walk.end_mem_vertices_of_edge h (!(H.bit false k))))).2
    change H.box (G.vertex (H.link false k) (H.bit false k)) = v at hL
    change H.box (G.vertex (H.link false k) (!(H.bit false k))) = v at hR
    rw [H.left_link] at hL
    rw [H.right_link] at hR
    have hn := hL.trans hR.symm
    cases hn
  have hf : f ∉ w.walk.edges := by
    rw [hPorts]
    simp only [List.mem_append,List.mem_singleton,not_or]
    refine ⟨⟨⟨⟨⟨⟨hNo _ l, ?_⟩,hNo _ rj⟩,?_⟩,hNo _ r⟩,?_⟩,hNo _ rk⟩
    · exact fun h => hjk (H.link_injective h).2.symm
    · exact fun h => Bool.false_ne_true (H.link_injective h).1
    · exact fun h => Bool.false_ne_true (H.link_injective h).1
  let C := insert f w.walk.edges.toFinset
  have hC : G.CircuitOn C w.walk.vertices.toFinset :=
    G.circuitOn_insert_closing_oriented f (H.bit false k) w.walk w.nodup hf
  refine ⟨C,w.walk.vertices.toFinset,Finset.insert_subset (H.link_mem false k)
    (fun e he => w.support e (List.mem_toFinset.mp he)),hC,fun v => (List.mem_toFinset).trans (hV v),
    ?_,?_,?_,?_,Finset.mem_insert_self ..⟩
  · have hn := w.walk.edges_nodup_of_vertices_nodup w.nodup
    change (insert f w.walk.edges.toFinset).card = _
    have hf' : f ∉ w.walk.edges.toFinset := fun h => hf (List.mem_toFinset.mp h)
    rw [Finset.card_insert_of_notMem hf',List.toFinset_card_of_nodup hn,hPorts]
    simp only [List.length_append,List.length_singleton]
    omega
  all_goals
    apply Finset.mem_insert_of_mem
    rw [List.mem_toFinset,hPorts]
    simp

end K23On

end Flow8.SignedGraph
