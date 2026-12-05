import Flow8.DevosSeed.LinkageCycle
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Option

namespace Flow8.DevosSeed.Linkage

open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- Add one new vertex adjacent precisely to the target set. -/
abbrev cone (S : Finset V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | some x, none => x ∈ S
    | none, some y => y ∈ S
    | none, none => False
  symm := ⟨by
    intro a b h
    rcases a with _ | a <;> rcases b with _ | b <;> try exact h
    exact G.symm.symm _ _ h⟩
  loopless := ⟨by
    intro a h
    rcases a with _ | a
    · exact h
    · exact G.loopless.irrefl a h⟩

abbrev coneHom (S : Finset V) : G →g cone G S where
  toFun := some
  map_rel' := id

theorem strip_cone_walk (S : Finset V) {u v : Option V}
    (p : (cone G S).Walk u v) :
    ∀ x y : V, u = some x → v = some y → none ∉ p.support →
      ∃ q : G.Walk x y, q.support.map some = p.support := by
  induction p with
  | @nil u =>
    intro x y hx hy _
    have hxy := Option.some.inj (hx.symm.trans hy)
    subst y
    exact ⟨.nil, by simp [hx]⟩
  | @cons u w v h p ih =>
    intro x y hx hy hn
    subst u
    cases w with
    | none =>
      apply (hn ?_).elim
      exact (List.mem_cons.mpr (Or.inr p.start_mem_support))
    | some z =>
      obtain ⟨q, hq⟩ := ih z y rfl hy (fun h => hn (List.mem_cons.mpr (Or.inr h)))
      exact ⟨.cons h q, by simp [hq]⟩

/-- One path can be truncated at its first visit to the target set. -/
theorem first_hit (S : Finset V) {x y : V} (p : G.Walk x y) (hy : y ∈ S) :
    ∃ z, ∃ q : G.Walk x z, z ∈ S ∧ q.support <+: p.support ∧
      ∀ w ∈ q.support, w ∈ S → w = z := by
  induction p with
  | @nil x =>
    exact ⟨x, .nil, hy, ⟨[], by simp⟩, by simp⟩
  | @cons x v y h p ih =>
    classical
    by_cases hx : x ∈ S
    · refine ⟨x, .nil, hx, ?_, by simp⟩
      exact ⟨p.support, rfl⟩
    · obtain ⟨z, q, hz, hpre, hfirst⟩ := ih hy
      obtain ⟨tail, htail⟩ := hpre
      refine ⟨z, .cons h q, hz, ⟨tail, ?_⟩, ?_⟩
      · simp [← htail]
      · intro w hw hs
        rcases List.mem_cons.mp hw with rfl | hm
        · exact (hx hs).elim
        · exact hfirst w hm hs

/-- Strip the final cone edge and truncate the path at its first target vertex. -/
private theorem path_from_cone (S : Finset V) {x : V}
    (p : (cone G S).Walk (some x) none) (hp : p.support.Nodup) :
    ∃ y, ∃ q : G.Walk x y, y ∈ S ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ∈ S → z = y) ∧
      ∀ z ∈ q.support, some z ∈ p.support := by
  have hnil : ¬ p.Nil := fun h => Option.some_ne_none x h.eq
  have hlast := p.adj_penultimate hnil
  obtain ⟨y, hy⟩ : ∃ y, p.penultimate = some y := by
    cases h : p.penultimate with
    | none =>
      rw [h] at hlast
      exact False.elim hlast
    | some y => exact ⟨y, rfl⟩
  have hmem : y ∈ S := (show (cone G S).Adj (some y) none from hy ▸ hlast)
  have hdrop := p.support_dropLast_concat hnil
  have hnDrop : p.dropLast.support.Nodup ∧ none ∉ p.dropLast.support := by
    rw [← hdrop, List.nodup_append'] at hp
    exact ⟨hp.1, fun h => List.disjoint_left.mp hp.2.2 h (by simp)⟩
  obtain ⟨w, hw⟩ := strip_cone_walk G S p.dropLast x y rfl hy hnDrop.2
  have hnW : w.support.Nodup :=
    List.Nodup.of_map some (hw.symm ▸ hnDrop.1)
  obtain ⟨z, q, hz, hprefix, hfirst⟩ := first_hit G S w hmem
  refine ⟨z, q, hz, Walk.IsPath.mk' (hprefix.sublist.nodup hnW), hfirst, ?_⟩
  intro a ha
  rw [← hdrop, ← hw]
  exact List.mem_append_left _ (List.mem_map_of_mem (hprefix.subset ha))

/-- A family of paths from the same vertex to distinct vertices of a target
set, sharing only their initial vertex and stopping at their first hit. -/
structure Fan (x : V) (S : Finset V) (k : ℕ) where
  terminal : Fin k → V
  path : (i : Fin k) → G.Walk x (terminal i)
  terminal_mem : ∀ i, terminal i ∈ S
  isPath : ∀ i, (path i).IsPath
  firstHit : ∀ i z, z ∈ (path i).support → z ∈ S → z = terminal i
  disjoint : ∀ i j, i ≠ j → ∀ z, z ∈ (path i).support →
    z ∈ (path j).support → z = x

def SeparatesTargets (x : V) (S C : Finset V) : Prop :=
  x ∉ C ∧ ∀ v ∈ S, ∀ p : G.Walk x v, ∃ u ∈ p.support, u ∈ C

/-- Finite vertex Menger specialized to paths from a vertex to a target set. -/
theorem fan_or_small_separator [Fintype V] (x : V) (S : Finset V)
    (hx : x ∉ S) (k : ℕ) :
    Nonempty (Fan G x S k) ∨ ∃ C : Finset V, C.card < k ∧ SeparatesTargets G x S C := by
  classical
  have hne : (some x : Option V) ≠ none := by simp
  have hna : ¬ (cone G S).Adj (some x) none := hx
  obtain ⟨n, ⟨C, hCard, hxC, hnC, hHit, _⟩, P, hP, hDisj, _⟩ :=
    MetaMathlibExt.menger_vertex (cone G S) (some x) none hne hna
  by_cases hn : k ≤ n
  · left
    let i (j : Fin k) : Fin n := ⟨j.val, j.isLt.trans_le hn⟩
    have hinj : Function.Injective i := fun _ _ h => Fin.ext (congrArg (fun j : Fin n => j.val) h)
    have hr (j : Fin k) := path_from_cone G S (P (i j)) (hP (i j))
    choose t p ht hp hfirst hsub using hr
    refine ⟨⟨t, p, ht, hp, hfirst, ?_⟩⟩
    intro j j' hj z hz hz'
    rcases hDisj (i j) (i j') (fun hij => hj (hinj hij))
      (some z) (hsub j z hz) (hsub j' z hz') with h | h
    · exact Option.some.inj h
    · contradiction
  · right
    let injSome : Function.Injective (some : V → Option V) := fun _ _ h => Option.some.inj h
    let D := C.preimage some injSome.injOn
    have hD (v : V) : v ∈ D ↔ some v ∈ C := Finset.mem_preimage
    refine ⟨D, ?_, (fun h => hxC ((hD _).mp h)), ?_⟩
    · have hle : D.card ≤ C.card := by
        rw [Finset.card_preimage]
        exact Finset.card_filter_le _ _
      omega
    · intro v hv p
      let Q := (p.map (coneHom G S)).concat (show (cone G S).Adj (some v) none from hv)
      obtain ⟨z, hz, hzC⟩ := hHit Q
      cases z with
      | none => exact (hnC hzC).elim
      | some a =>
        refine ⟨a, ?_, (hD _).mpr hzC⟩
        unfold Q at hz
        rw [Walk.support_concat, Walk.support_map, List.mem_append] at hz
        rcases hz with hz | hz
        · simpa [coneHom] using hz
        · simp at hz

end Flow8.DevosSeed.Linkage
