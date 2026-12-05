import Flow8.DevosSeed.ClaimNineAvoidBase
import Flow8.DevosSeed.CircularCrossings

/-! A degree-two quotient vertex can be avoided while retaining a
connected bridgeless support with a proper odd circuit. -/

namespace Flow8.DevosSeed.LinkageObstruction.CircularFrame

open Flow8.DevosSeed.CircleInterval
open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} (C : CircularFrame G)

structure OddLink (A : Finset E) (a b : Fin C.n) where
  walk : G.ActualWalk (C.v a) (C.v b)
  nodup : walk.vertices.Nodup
  supported : ∀ e ∈ walk.edges, e ∈ A
  off_edges : ∀ e ∈ walk.edges, e ∉ C.edgeSupport
  off_vertices : ∀ v ∈ walk.vertices, v ∈ C.vertexSupport → v = C.v a ∨ v = C.v b
  one_negative : G.negCount walk.edges.toFinset = 1

namespace OddLink

variable {C} {A : Finset E} {a b : Fin C.n}

noncomputable def reverse (p : C.OddLink A a b) : C.OddLink A b a where
  walk := p.walk.reverse
  nodup := by simpa using p.nodup
  supported := fun e he => p.supported e (by simpa using he)
  off_edges := fun e he => p.off_edges e (by simpa using he)
  off_vertices := fun v hv hr => (p.off_vertices v (by simpa using hv) hr).symm
  one_negative := by simpa using p.one_negative

theorem endpoints_not_degree_two (p : C.OddLink A a b) (hP : C.edgeSupport ⊆ A)
    (hab : a ≠ b) :
    G.subgraphDegree A (C.v a) ≠ 2 ∧ G.subgraphDegree A (C.v b) ≠ 2 := by
  have hp : p.walk.edges ≠ [] := p.walk.edges_ne_nil_of_endpoints_ne (fun h => hab (C.inj_v h))
  have check (x : V) (hx : x ∈ p.walk.vertices) (hr : x ∈ C.vertexSupport) :
      G.subgraphDegree A x ≠ 2 := by
    obtain ⟨e,he,i,hi⟩ := p.walk.exists_incidence_of_mem_vertices_of_ne_nil hp hx
    intro h
    have hD : G.subgraphDegree C.edgeSupport x = G.subgraphDegree A x := (C.circuit.degree x hr).trans h.symm
    exact p.off_edges e he (G.endpoint_mem_of_same_subgraphDegree hP (p.supported e he) i (hi.symm ▸ hD))
  exact ⟨check _ p.walk.start_mem_vertices (C.vertex_mem a),
    check _ p.walk.end_mem_vertices (C.vertex_mem b)⟩

theorem odd_circuit_using_forward_arc (p : C.OddLink A a b)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hRim : C.edgeSupport ⊆ A) (hPos : ∀ e ∈ C.edgeSupport, ¬ G.negative e) :
    ∃ D Y, D ⊆ A ∧ G.CircuitOn D Y ∧ ¬ G.BalancedOn D ∧
      (∀ e, e ∈ D ↔ e ∈ p.walk.edges ∨ ∃ i, ArcEdgeIndex a b i ∧ C.e i = e) ∧
      (∀ v, v ∈ Y ↔ v ∈ p.walk.vertices ∨ ∃ i, ArcVertexIndex a b i ∧ C.v i = v) := by
  classical
  obtain ⟨r,_,hrND,hrE,hrV⟩ := exists_circular_simple_arc G C.v C.e C.inj_v C.inj_e C.step a b
  have hrC (e : E) (he : e ∈ r.edges) : e ∈ C.edgeSupport := by
    obtain ⟨i,_,rfl⟩ := (hrE _).mp he
    exact C.edge_mem i
  let w := p.walk.append r.reverse
  let D := w.edges.toFinset
  have hE (e : E) : e ∈ w.edges ↔ e ∈ p.walk.edges ∨ e ∈ r.edges := by simp [w]
  have hW (e : E) (he : e ∈ w.edges) : e ∈ A :=
    ((hE e).mp he).elim (p.supported e) (fun h => hRim (hrC e h))
  have hTrail : w.edges.Nodup := by
    rw [show w.edges = p.walk.edges ++ r.edges.reverse by simp [w], List.nodup_append',List.nodup_reverse]
    exact ⟨p.walk.edges_nodup_of_vertices_nodup p.nodup,hrND,
      fun e he he' => p.off_edges e he (hrC e (List.mem_reverse.mp he'))⟩
  have hNegEq : D.filter G.negative = p.walk.edges.toFinset.filter G.negative := by
    ext e
    simp only [D,Finset.mem_filter,List.mem_toFinset,hE]
    constructor
    · rintro ⟨hp | hr,hN⟩
      · exact ⟨hp,hN⟩
      · exact (hPos e (hrC e hr) hN).elim
    · rintro ⟨hp,hN⟩
      exact ⟨Or.inl hp,hN⟩
  have hNegD : G.negCount D = 1 := by
    unfold negCount
    rw [hNegEq]
    exact p.one_negative
  have hne : w.edges ≠ [] := by
    intro h
    have hZero : G.negCount D = 0 := by simp [D,h,negCount]
    omega
  have hCirc := G.circuitOn_of_nonempty_closed_trail_subcubic w hne hTrail hW hMax
  have hUn : ¬ G.BalancedOn D := by
    apply G.unbalanced_of_even_support_odd_neg D (hCirc.even_degrees G)
    rw [hNegD]
    decide
  refine ⟨D,w.vertices.toFinset,fun e he => hW e (List.mem_toFinset.mp he),hCirc,hUn,?_,?_⟩
  · intro e
    rw [List.mem_toFinset,hE,hrE]
  · intro v
    simp only [List.mem_toFinset,w,mem_vertices_append,vertices_reverse,List.mem_reverse,hrV]

theorem exists_avoiding_orientation (p : C.OddLink A a b) (hab : a ≠ b)
    {z : Fin C.n} (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ i j, ∃ q : C.OddLink A i j,
      ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ∧ ¬ ArcVertexIndex i j z ∧
      (∀ e, e ∈ q.walk.edges ↔ e ∈ p.walk.edges) ∧
      ∀ v, v ∈ q.walk.vertices ↔ v ∈ p.walk.vertices := by
  classical
  by_cases h : ArcVertexIndex a b z
  · exact ⟨b,a,p.reverse,Or.inr ⟨rfl,rfl⟩,fun hf => ((arcVertex_reverse_iff_not hab hza hzb).mp hf) h,
      fun e => by simp [reverse],fun v => by simp [reverse]⟩
  · exact ⟨a,b,p,Or.inl ⟨rfl,rfl⟩,h,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

end OddLink

theorem avoid_off_rim_using_link {A : Finset E} {a b : Fin C.n} {z : V}
    (p : C.OddLink A a b) (hRim : C.edgeSupport ⊆ A) (hPos : ∀ e ∈ C.edgeSupport, ¬ G.negative e)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hzR : z ∉ C.vertexSupport) (hzP : z ∉ p.walk.vertices) :
    Nonempty (G.AvoidingCircuitCertificate A z) := by
  obtain ⟨D,Y,hD,hCir,hUn,hEd,hV⟩ := p.odd_circuit_using_forward_arc hMax hRim hPos
  have hMeet : C.v a ∈ Y := (hV _).mpr (Or.inl p.walk.start_mem_vertices)
  have hx : z ∉ Y := by
    intro hz
    rcases (hV _).mp hz with hz' | ⟨i,_,rfl⟩
    · exact hzP hz'
    · exact hzR (C.vertex_mem i)
  have hProper : C.e b ∉ D := by
    intro he
    rcases (hEd _).mp he with h | ⟨i,hi,heq⟩
    · exact p.off_edges _ h (C.edge_mem b)
    · exact arcEdge_not_end a b ((C.inj_e heq) ▸ hi)
  exact G.exists_avoidingCircuitCertificate_of_two_circuits hCir C.circuit hD hRim
    hMeet (C.vertex_mem a) hUn ⟨C.e b,C.edge_mem b,hProper⟩ hx hzR

/-- Two crossed negative links and the positive rim retain a proper
unbalanced circuit after any ambient degree-two vertex is omitted. -/
theorem avoid_degree_two_with_crossed_links {A : Finset E} {a c b d : Fin C.n} {z : V}
    (p : C.OddLink A a c) (q : C.OddLink A b d)
    (hac : a ≠ c) (hbd : b ≠ d) (hba : b ≠ a) (hbc : b ≠ c)
    (hda : d ≠ a) (hdc : d ≠ c)
    (hAlt : InOpenCyclicArc a c b ≠ InOpenCyclicArc a c d)
    (hRim : C.edgeSupport ⊆ A) (hPos : ∀ e ∈ C.edgeSupport, ¬ G.negative e)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hpq : List.Disjoint p.walk.vertices q.walk.vertices) (hz : G.subgraphDegree A z = 2) :
    Nonempty (G.AvoidingCircuitCertificate A z) := by
  classical
  by_cases hzR : z ∈ C.vertexSupport
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hzR
    have hpD := p.endpoints_not_degree_two hRim hac
    have hqD := q.endpoints_not_degree_two hRim hbd
    have hia : i ≠ a := fun h => hpD.1 (h ▸ hz)
    have hic : i ≠ c := fun h => hpD.2 (h ▸ hz)
    have hib : i ≠ b := fun h => hqD.1 (h ▸ hz)
    have hid : i ≠ d := fun h => hqD.2 (h ▸ hz)
    have hpNV : C.v i ∉ p.walk.vertices := fun h =>
      (p.off_vertices _ h (C.vertex_mem i)).elim (fun h => hia (C.inj_v h)) (fun h => hic (C.inj_v h))
    have hqNV : C.v i ∉ q.walk.vertices := fun h =>
      (q.off_vertices _ h (C.vertex_mem i)).elim (fun h => hib (C.inj_v h)) (fun h => hid (C.inj_v h))
    obtain ⟨a',c',p',hpO,hpNo,hpE,hpV⟩ := p.exists_avoiding_orientation hac hia hic
    obtain ⟨b',d',q',hqO,hqNo,hqE,hqV⟩ := q.exists_avoiding_orientation hbd hib hid
    obtain ⟨j,hjp,hjq⟩ := interlaced_arc_meet hac hbd hba hbc hda hdc hAlt hpO hqO
    obtain ⟨D,X,hD,hDX,hDU,hDE,hXV⟩ := p'.odd_circuit_using_forward_arc hMax hRim hPos
    obtain ⟨Q,Y,hQ,hQY,_,hQE,hYV⟩ := q'.odd_circuit_using_forward_arc hMax hRim hPos
    have hNotV {u v : Fin C.n} {r : C.OddLink A u v} {Z : Finset V}
        (hZ : ∀ w, w ∈ Z ↔ w ∈ r.walk.vertices ∨ ∃ j, ArcVertexIndex u v j ∧ C.v j = w)
        (hr : C.v i ∉ r.walk.vertices) (hArc : ¬ ArcVertexIndex u v i) : C.v i ∉ Z := by
      intro h
      rcases (hZ _).mp h with h | ⟨j,hj,he⟩
      · exact hr h
      · exact hArc ((C.inj_v he) ▸ hj)
    have hXN : C.v i ∉ X := hNotV hXV (fun h => hpNV ((hpV _).mp h)) hpNo
    have hYN : C.v i ∉ Y := hNotV hYV (fun h => hqNV ((hqV _).mp h)) hqNo
    have hQProper : ∃ e ∈ Q, e ∉ D := by
      have hNon : (q.walk.edges.toFinset.filter G.negative).Nonempty :=
        Finset.card_pos.mp (by change 0 < G.negCount q.walk.edges.toFinset; rw [q.one_negative]; decide)
      obtain ⟨e,he⟩ := hNon
      have heq := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
      refine ⟨e,(hQE _).mpr (Or.inl ((hqE _).mpr heq)),?_⟩
      intro heD
      rcases (hDE _).mp heD with hp | ⟨i,_,rfl⟩
      · exact hpq (p.walk.end_mem_vertices_of_edge ((hpE _).mp hp) false)
          (q.walk.end_mem_vertices_of_edge heq false)
      · exact q.off_edges _ heq (C.edge_mem i)
    exact G.exists_avoidingCircuitCertificate_of_two_circuits hDX hQY hD hQ
      ((hXV _).mpr (Or.inr ⟨j,hjp,rfl⟩)) ((hYV _).mpr (Or.inr ⟨j,hjq,rfl⟩))
      hDU hQProper hXN hYN
  · by_cases hpN : z ∈ p.walk.vertices
    · exact C.avoid_off_rim_using_link q hRim hPos hMax hzR (fun hq => hpq hpN hq)
    · exact C.avoid_off_rim_using_link p hRim hPos hMax hzR hpN

end Flow8.DevosSeed.LinkageObstruction.CircularFrame
