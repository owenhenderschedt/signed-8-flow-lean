-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.ZeroCons
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgeDisjoint
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathEdgeSet
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathVertexSet
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let G be a finite directed multigraph and let p and q be EdgePaths over G whose first vertices are
equal and whose last vertices are equal; the common first and last vertices may coincide. Assume
EdgeDisjoint p q. Write the stored data of p as consecutive vertex slots v₀, …, vₙ and edge slots
e₀, …, eₙ₋₁, and similarly for q. For each edge slot eᵢ of p, take the two-element endpoint multiset
containing vᵢ and vᵢ₊₁; this is the endpoint pair certified by the symmetric underlying Graph.IsLink
eᵢ vᵢ vᵢ₊₁. Define Occ(p,q) to be the multiset sum of all such two-element endpoint multisets from
every edge-slot position of p and every edge-slot position of q. Thus repeated edge labels
contribute once for each stored occurrence, and a loop contributes two copies of its coincident
endpoint. Then, for every vertex v in pathVertexSet p ∪ pathVertexSet q, the exact natural-number
conclusion is Even (Multiset.countP (fun w => w = v) (Occ(p,q))). Vertices outside this finite
support have count zero, so the same even-incidence conclusion holds for every vertex of G. The
parity object is this occurrence multiset, not the deduplicated support Finset pathEdgeSet p ∪
pathEdgeSet q; no simplicity or nonempty-path assumption is added, and the global-label EdgeDisjoint
hypothesis remains the accepted pathEdgeSet-based relation.
-/
lemma pathUnion_even_incidence {α β : Type*}
    {G : FiniteDirectedMultigraph α β}
    (p q : EdgePath G)
    (hfirst : p.1.1.head? = q.1.1.head?)
    (hlast : p.1.1.getLast? = q.1.1.getLast?)
    (hdisjoint : EdgeDisjoint p q) :
    letI : DecidableEq α := Classical.decEq α
    let occurrences : Multiset α :=
      Multiset.ofList
        ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]) ++
          (q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]))
    ∀ v ∈ pathVertexSet p ∪ pathVertexSet q,
      Even (Multiset.countP (fun w => w = v) occurrences) := by
  classical
  dsimp only
  intro v hv
  have _hdisjoint : EdgeDisjoint p q := hdisjoint
  have even_add_congr {m n k : ℕ} (h : Even m ↔ Even n) :
      Even (m + k) ↔ Even (n + k) := by
    constructor
    · intro hm
      exact (Nat.even_add).mpr (h.symm.trans ((Nat.even_add).mp hm))
    · intro hn
      exact (Nat.even_add).mpr (h.trans ((Nat.even_add).mp hn))
  have path_parity :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (Even (Multiset.countP (fun w => w = v)
            (Multiset.ofList
              ((es.zip (vs.zip vs.tail)).flatMap
                (fun step => [step.2.1, step.2.2])))) ↔
          Even ((if vs.head? = some v then 1 else 0) +
            (if vs.getLast? = some v then 1 else 0))) := by
    intro vs es hlen
    induction es generalizing vs with
    | nil =>
        cases vs with
        | nil =>
            simp at hlen
        | cons a rest =>
            cases rest with
            | nil =>
                simp
            | cons b rest =>
                simp at hlen
    | cons e es ih =>
        cases vs with
        | nil =>
            simp at hlen
        | cons a rest =>
            cases rest with
            | nil =>
                simp at hlen
            | cons b rest =>
                have hlen' : rest.length = es.length := by
                  simpa using hlen
                have htail : (b :: rest).length = es.length + 1 := by
                  simpa using hlen'
                have ih' := ih (b :: rest) htail
                by_cases hb : b = v
                · simp only [List.tail_cons, List.zip_cons_cons, List.flatMap_cons,
                    List.cons_append, List.nil_append, List.head?_cons,
                    Option.some.injEq, List.getLast?_cons_cons] at ih' ⊢
                  rw [← Multiset.cons_coe, Multiset.countP_cons,
                    ← Multiset.cons_coe, Multiset.countP_cons]
                  have h1 := even_add_congr
                    (k := if b = v then 1 else 0) ih'
                  have h2 := even_add_congr
                    (k := if a = v then 1 else 0) h1
                  exact h2.trans (by
                    simp [hb, Nat.add_comm, Nat.even_add])
                · simp only [List.tail_cons, List.zip_cons_cons, List.flatMap_cons,
                    List.cons_append, List.nil_append, List.head?_cons,
                    Option.some.injEq, List.getLast?_cons_cons] at ih' ⊢
                  rw [← Multiset.cons_coe, Multiset.countP_cons,
                    ← Multiset.cons_coe, Multiset.countP_cons]
                  have h1 := even_add_congr
                    (k := if b = v then 1 else 0) ih'
                  have h2 := even_add_congr
                    (k := if a = v then 1 else 0) h1
                  exact h2.trans (by
                    simp [hb, Nat.add_comm, Nat.even_add])
  have hp := path_parity p.1.1 p.1.2 p.2.1
  have hq := path_parity q.1.1 q.1.2 q.2.1
  have hend :
      (if p.1.1.head? = some v then 1 else 0) +
          (if p.1.1.getLast? = some v then 1 else 0) =
        (if q.1.1.head? = some v then 1 else 0) +
          (if q.1.1.getLast? = some v then 1 else 0) := by
    rw [hfirst, hlast]
  have hpar :
      Even (Multiset.countP (fun w => w = v)
        (Multiset.ofList
          ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2])))) ↔
        Even (Multiset.countP (fun w => w = v)
          (Multiset.ofList
            ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2])))) := by
    calc
      _ ↔ Even ((if p.1.1.head? = some v then 1 else 0) +
          (if p.1.1.getLast? = some v then 1 else 0)) := hp
      _ ↔ Even ((if q.1.1.head? = some v then 1 else 0) +
          (if q.1.1.getLast? = some v then 1 else 0)) := by rw [hend]
      _ ↔ _ := hq.symm
  rw [← Multiset.coe_add, Multiset.countP_add]
  exact (Nat.even_add).2 hpar
