import Flow8.DevosSeed.LinkageFan

namespace Flow8.DevosSeed.Linkage

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Pairwise vertex-disjoint paths between two finite terminal sets,
meeting each set only in the appropriate endpoint. -/
structure SetLinkage (A B : Finset V) (k : ℕ) where
  source : Fin k → V
  target : Fin k → V
  path : (i : Fin k) → G.Walk (source i) (target i)
  source_mem : ∀ i, source i ∈ A
  target_mem : ∀ i, target i ∈ B
  isPath : ∀ i, (path i).IsPath
  source_only : ∀ i v, v ∈ (path i).support → v ∈ A → v = source i
  target_only : ∀ i v, v ∈ (path i).support → v ∈ B → v = target i
  disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support

/-- A separator meeting every path from a vertex of A to a vertex of B.
Unlike a vertex-to-vertex separator, this may include terminals. -/
def SeparatesSets (A B C : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ C

private theorem from_cone_source (A : Finset V) {v : V}
    (p : (cone G A).Walk none (some v)) (hp : p.support.Nodup) :
    ∃ a, ∃ q : G.Walk a v, a ∈ A ∧ q.IsPath ∧
      ∀ u ∈ q.support, some u ∈ p.support := by
  have hnon := Walk.not_nil_of_ne (p := p) (by simp)
  obtain ⟨a,ha⟩ : ∃ a, p.snd = some a := by
    have h := p.adj_snd hnon
    cases hs : p.snd with
    | none =>
      rw [hs] at h
      exact False.elim h
    | some a => exact ⟨a,rfl⟩
  have hadj := p.adj_snd hnon
  rw [ha] at hadj
  have haA : a ∈ A := hadj
  have hSupport := p.cons_support_tail hnon
  have htail : none ∉ p.tail.support ∧ p.tail.support.Nodup := by
    rw [← hSupport, List.nodup_cons] at hp
    exact hp
  obtain ⟨q,hq⟩ := strip_cone_walk G A p.tail a v ha rfl htail.1
  have hpath : q.IsPath := Walk.IsPath.mk' (List.Nodup.of_map _ (hq.symm ▸ htail.2))
  refine ⟨a,q,haA,hpath,?_⟩
  intro u hu
  rw [← hSupport, ← hq]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem hu)

/-- Set-to-set Menger, derived from the checked two-vertex theorem
by adding a new source adjacent exactly to A. -/
theorem set_linkage_or_small_separator [Fintype V] [DecidableEq V]
    (A B : Finset V) (k : ℕ) :
    Nonempty (SetLinkage G A B k) ∨ ∃ C : Finset V, C.card < k ∧ SeparatesSets G A B C := by
  classical
  let B' : Finset (Option V) := B.image some
  have hB' (v : V) : some v ∈ B' ↔ v ∈ B := by simp [B']
  have hnone : none ∉ B' := by simp [B']
  rcases fan_or_small_separator (cone G A) none B' hnone k with hF | ⟨C,hC,hSep⟩
  · obtain ⟨F⟩ := hF
    have hPath (i : Fin k) : ∃ a b, ∃ p : G.Walk a b,
        a ∈ A ∧ b ∈ B ∧ p.IsPath ∧ (∀ v ∈ p.support, v ∈ A → v = a) ∧
          (∀ v ∈ p.support, v ∈ B → v = b) ∧
            ∀ v ∈ p.support, some v ∈ (F.path i).support := by
      obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp (F.terminal_mem i)
      change some b = F.terminal i at hbe
      let c := (F.path i).copy rfl hbe.symm
      have hc : c.support.Nodup := by simpa [c] using (F.isPath i).support_nodup
      obtain ⟨a,q,ha,hq,hsub⟩ := from_cone_source G A c hc
      obtain ⟨a',r,ha',hPrefix,hA⟩ := first_hit G A q.reverse ha
      have hr : r.IsPath := Walk.IsPath.mk' (hPrefix.sublist.nodup hq.reverse.support_nodup)
      have hRsub (v : V) (hv : v ∈ r.reverse.support) : some v ∈ (F.path i).support := by
        have hvR : v ∈ r.support := by simpa using hv
        have hvQ : v ∈ q.support := by simpa using hPrefix.subset hvR
        simpa [c] using hsub v hvQ
      refine ⟨a',b,r.reverse,ha',hb,hr.reverse,?_,?_,hRsub⟩
      · intro v hv hvA
        exact hA v (by simpa using hv) hvA
      · intro v hv hvB
        exact Option.some.inj ((F.firstHit i (some v) (hRsub v hv) ((hB' v).mpr hvB)).trans hbe.symm)
    choose a b p ha hb hp hA hB hSub using hPath
    left
    refine ⟨⟨a,b,p,ha,hb,hp,hA,hB,?_⟩⟩
    intro i j hne v hv hv'
    exact Option.some_ne_none v (F.disjoint i j hne _ (hSub i v hv) (hSub j v hv'))
  · right
    let inject : Function.Injective (some : V → Option V) := fun _ _ h => Option.some.inj h
    let D : Finset V := C.preimage some inject.injOn
    have hD (v : V) : v ∈ D ↔ some v ∈ C := Finset.mem_preimage
    have hle : D.card ≤ C.card := by
      rw [Finset.card_preimage]
      exact Finset.card_filter_le _ _
    refine ⟨D,by omega,?_⟩
    intro a ha b hb p
    let R : (cone G A).Walk none (some b) :=
      .cons (show (cone G A).Adj none (some a) from ha) (p.map (coneHom G A))
    obtain ⟨v,hvp,hvC⟩ := hSep.2 (some b) ((hB' b).mpr hb) R
    cases v with
    | none => exact (hSep.1 hvC).elim
    | some v =>
      refine ⟨v,?_,(hD v).mpr hvC⟩
      dsimp only [R,Walk.support_cons] at hvp
      rcases List.mem_cons.mp hvp with he | hv
      · contradiction
      · simpa using hv

end Flow8.DevosSeed.Linkage
