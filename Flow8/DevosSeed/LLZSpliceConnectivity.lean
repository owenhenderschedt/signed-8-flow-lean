import Flow8.DevosSeed.LLZSpliceGraph
import Flow8.DevosSeed.LinkageCycle

/-! Vertex connectivity is preserved when a vertex of the outside
graph is replaced by a two-connected local part with two distinct
attachment vertices. The paths retain the incidence multigraph. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage
open Flow8.DevosSeed.LinkageObstruction

variable {W J U L : Type*} [DecidableEq W]
variable (H : SignedGraph W J) (F : SignedGraph U L) (x : W)
variable (hinge : ∀ (e : J) (b : Bool), H.vertex e b = x → U)

private def spliceOuterHom :
    H.underlying.induce {w | w ≠ x} →g (H.spliceVertex F x hinge).underlying where
  toFun := Sum.inl
  map_rel' := by
    intro a b h
    obtain ⟨hne,e,i,ha,hb⟩ := h
    refine ⟨fun he => hne (congrArg Subtype.val (Sum.inl.inj he)),.inl e,i,?_,?_⟩
    · have hE : H.vertex e i ≠ x := fun hh => a.property (ha.symm.trans hh)
      change H.spliceOldEnd x hinge e i = .inl a
      rw [H.spliceOldEnd_inl hinge e i hE]
      exact congrArg Sum.inl (Subtype.ext ha)
    · have hE : H.vertex e (!i) ≠ x := fun hh => b.property (hb.symm.trans hh)
      change H.spliceOldEnd x hinge e (!i) = .inl b
      rw [H.spliceOldEnd_inl hinge e (!i) hE]
      exact congrArg Sum.inl (Subtype.ext hb)

private def spliceInnerHom :
    F.underlying →g (H.spliceVertex F x hinge).underlying where
  toFun := Sum.inr
  map_rel' := by
    intro a b h
    obtain ⟨hne,e,i,ha,hb⟩ := h
    exact ⟨fun hh => hne (Sum.inr.inj hh),.inr e,i,congrArg Sum.inr ha,congrArg Sum.inr hb⟩

/-- Every specified old incidence from the replaced vertex to the
outside produces the corresponding hinge edge. -/
theorem splice_hinge_adj (e : J) (b : Bool) (he : H.vertex e b = x)
    (ho : H.vertex e (!b) ≠ x) :
    (H.spliceVertex F x hinge).underlying.Adj
      (.inr (hinge e b he)) (.inl ⟨H.vertex e (!b),ho⟩) := by
  refine ⟨by simp,.inl e,b,?_,?_⟩
  · exact H.spliceOldEnd_inr hinge e b he
  · exact H.spliceOldEnd_inl hinge e (!b) ho

private theorem outer_walk_avoids_inner (c : U) {a b : W}
    (p : H.underlying.Walk a b) (hp : x ∉ p.support) :
    ∃ q : (H.spliceVertex F x hinge).underlying.Walk
      (.inl ⟨a,fun h => hp (h ▸ p.start_mem_support)⟩)
      (.inl ⟨b,fun h => hp (h ▸ p.end_mem_support)⟩),
      Sum.inr c ∉ q.support := by
  have ho (w : W) (hw : w ∈ p.support) : w ∈ ({w | w ≠ x} : Set W) := by
    change w ≠ x
    intro h
    exact hp (h ▸ hw)
  let p' := p.induce {w | w ≠ x} ho
  refine ⟨p'.map (spliceOuterHom H F x hinge),?_⟩
  intro hc
  have hh := Walk.support_map (spliceOuterHom H F x hinge) p'
  have hc' := Eq.mp (congrArg (fun s : List (RefinedVertices x U) => Sum.inr c ∈ s) hh) hc
  obtain ⟨z,_,hz⟩ := List.mem_map.mp hc' 
  change Sum.inl z = Sum.inr c at hz
  contradiction

private theorem inner_walk_avoids_outer (c : {w : W // w ≠ x}) {a b : U}
    (p : F.underlying.Walk a b) :
    Sum.inl c ∉ (p.map (spliceInnerHom H F x hinge)).support := by
  intro hc
  rw [Walk.support_map] at hc
  obtain ⟨z,_,hz⟩ := List.mem_map.mp hc
  change Sum.inr z = Sum.inl c at hz
  contradiction

private theorem inner_walk_avoids_inner {c a b : U}
    (p : F.underlying.Walk a b) (hp : c ∉ p.support) :
    Sum.inr c ∉ (p.map (spliceInnerHom H F x hinge)).support := by
  intro hc
  rw [Walk.support_map] at hc
  obtain ⟨z,hz,hz'⟩ := List.mem_map.mp hc
  change Sum.inr z = Sum.inr c at hz'
  exact hp (Sum.inr.inj hz' ▸ hz)

/-- A walk to the old vertex first enters the local part at some hinge.
It can be lifted up to that first entry and then joined to any local
vertex while avoiding the prescribed exterior vertex. -/
private theorem outer_to_inner_avoiding_outer
    (hF : F.underlying.Preconnected) (c : {w : W // w ≠ x}) (target : U)
    {a : W} (p : H.underlying.Walk a x) (ha : a ≠ x) (hc : c.val ∉ p.support) :
    ∃ q : (H.spliceVertex F x hinge).underlying.Walk (.inl ⟨a,ha⟩) (.inr target),
      Sum.inl c ∉ q.support := by
  classical
  have aux {a z : W} (p : H.underlying.Walk a z) (hz : z = x)
      (ha : a ≠ x) (hc : c.val ∉ p.support) :
      ∃ q : (H.spliceVertex F x hinge).underlying.Walk (.inl ⟨a,ha⟩) (.inr target),
        Sum.inl c ∉ q.support := by
    induction p with
    | nil => exact (ha hz).elim
    | @cons a b w h p ih =>
      have haC : a ≠ c.val := fun he => hc (he ▸ (Walk.cons h p).start_mem_support)
      have hc' : c.val ∉ p.support := fun he => hc (List.mem_cons_of_mem _ he)
      by_cases hb : b = x
      · subst b
        obtain ⟨_,e,i,houtside,hinner⟩ := h
        let y := hinge e (!i) hinner
        have hEnter : (H.spliceVertex F x hinge).underlying.Adj (.inl ⟨a,ha⟩) (.inr y) := by
          refine ⟨by simp,.inl e,i,?_,?_⟩
          · have hEnd : H.vertex e i ≠ x := fun h => ha (houtside.symm ▸ h)
            change H.spliceOldEnd x hinge e i = .inl ⟨a,ha⟩
            rw [H.spliceOldEnd_inl hinge e i hEnd]
            exact congrArg Sum.inl (Subtype.ext houtside)
          · exact H.spliceOldEnd_inr hinge e (!i) hinner
        obtain ⟨r⟩ := hF y target
        refine ⟨.cons hEnter (r.map (spliceInnerHom H F x hinge)),?_⟩
        simp only [Walk.support_cons,List.mem_cons,Sum.inl.injEq,Subtype.ext_iff,not_or]
        exact ⟨Ne.symm haC,inner_walk_avoids_outer H F x hinge c r⟩
      · obtain ⟨q,hq⟩ := ih hz hb hc'
        have hStep : (H.spliceVertex F x hinge).underlying.Adj
            (.inl ⟨a,ha⟩) (.inl ⟨b,hb⟩) :=
          (spliceOuterHom H F x hinge).map_rel' (show
            (H.underlying.induce {w | w ≠ x}).Adj ⟨a,ha⟩ ⟨b,hb⟩ from h)
        refine ⟨.cons hStep q,?_⟩
        simp only [Walk.support_cons,List.mem_cons,Sum.inl.injEq,Subtype.ext_iff,not_or]
        exact ⟨Ne.symm haC,hq⟩
  exact aux p rfl ha hc

/-- The local part need not have a third vertex of its own: a connected
part that remains connected after deleting any vertex suffices. This
also covers a local two-vertex path. -/
theorem spliceVertex_twoConnected_of_local (hH : TwoConnected H.underlying)
    (hFconn : F.underlying.Preconnected) (hFav : AvoidsOne F.underlying)
    (e f : J) (b d : Bool) (he : H.vertex e b = x) (hf : H.vertex f d = x)
    (heOut : H.vertex e (!b) ≠ x) (hfOut : H.vertex f (!d) ≠ x)
    (hPorts : hinge e b he ≠ hinge f d hf) :
    TwoConnected (H.spliceVertex F x hinge).underlying := by
  classical
  let K := (H.spliceVertex F x hinge).underlying
  let v := hinge e b he
  let w := hinge f d hf
  have hThird : ∀ a b : RefinedVertices x U, a ≠ b → ∃ q, q ≠ a ∧ q ≠ b := by
    let r : RefinedVertices x U := .inl ⟨H.vertex e (!b),heOut⟩
    intro a b hab
    by_contra! hn
    have hV : Sum.inr v = a ∨ Sum.inr v = b := by tauto
    have hW : Sum.inr w = a ∨ Sum.inr w = b := by tauto
    have hR : r = a ∨ r = b := by tauto
    have hVW : (Sum.inr v : RefinedVertices x U) ≠ Sum.inr w := fun h => hPorts (Sum.inr.inj h)
    have hRV : r ≠ Sum.inr v := by simp [r]
    have hRW : r ≠ Sum.inr w := by simp [r]
    rcases hV with h₁ | h₁ <;> rcases hW with h₂ | h₂ <;> rcases hR with h₃ | h₃ <;> grind
  have hAvoid : AvoidsOne K := by
    intro c p q hp hq
    have via (z : RefinedVertices x U)
        (have_routes : ∀ a, a ≠ c → ∃ r : K.Walk a z, c ∉ r.support) :
        ∃ r : K.Walk p q, c ∉ r.support := by
      obtain ⟨r,hr⟩ := have_routes p hp
      obtain ⟨s,hs⟩ := have_routes q hq
      refine ⟨r.append s.reverse,?_⟩
      intro hh
      rcases (Walk.mem_support_append_iff r s.reverse).mp hh with hh | hh
      · exact hr hh
      · exact hs (by simpa using hh)
    cases c with
    | inl c =>
      apply via (.inr v)
      intro a ha
      cases a with
      | inl a =>
        have ha' : a.val ≠ c.val := fun h => ha (congrArg Sum.inl (Subtype.ext h))
        obtain ⟨p,hp⟩ := hH.avoidsOne c.val a.val x ha' (Ne.symm c.property)
        exact outer_to_inner_avoiding_outer H F x hinge hFconn c v p a.property hp
      | inr a =>
        obtain ⟨p⟩ := hFconn a v
        exact ⟨p.map (spliceInnerHom H F x hinge),inner_walk_avoids_outer H F x hinge c p⟩
    | inr c =>
      have stay (g : J) (i : Bool) (hg : H.vertex g i = x) (hg' : H.vertex g (!i) ≠ x)
          (hNot : hinge g i hg ≠ c) :
          ∃ r : K.Walk p q, Sum.inr c ∉ r.support := by
        let a : {w : W // w ≠ x} := ⟨H.vertex g (!i),hg'⟩
        let port := hinge g i hg
        apply via (.inl a)
        intro k hk
        cases k with
        | inl k =>
          obtain ⟨r,hr⟩ := hH.avoidsOne x k.val a.val k.property a.property
          exact outer_walk_avoids_inner H F x hinge c r hr
        | inr k =>
          have hk' : k ≠ c := fun h => hk (congrArg Sum.inr h)
          obtain ⟨r,hr⟩ := hFav c k port hk' hNot
          let r' := r.map (spliceInnerHom H F x hinge)
          let s := (H.splice_hinge_adj F x hinge g i hg hg').toWalk
          refine ⟨r'.append s,?_⟩
          intro hm
          rcases (Walk.mem_support_append_iff r' s).mp hm with hm | hm
          · exact inner_walk_avoids_inner H F x hinge r hr hm
          · have hh : c = port := by
              change Sum.inr c ∈ ([Sum.inr port,Sum.inl a] : List (RefinedVertices x U)) at hm
              simpa using hm
            exact hNot hh.symm
      by_cases hv : v = c
      · exact stay f d hf hfOut (fun hw => hPorts (hv.trans hw.symm))
      · exact stay e b he heOut hv
  refine ⟨?_,hAvoid,hThird⟩
  intro a b
  by_cases h : a = b
  · exact h ▸ SimpleGraph.Reachable.refl _
  · obtain ⟨c,hca,hcb⟩ := hThird a b h
    obtain ⟨p,_⟩ := hAvoid c a b hca.symm hcb.symm
    exact ⟨p⟩

/-- Replacing a vertex by a two-connected graph at distinct local
ports preserves two-vertex connectivity. -/
theorem spliceVertex_twoConnected (hH : TwoConnected H.underlying) (hF : TwoConnected F.underlying)
    (e f : J) (b d : Bool) (he : H.vertex e b = x) (hf : H.vertex f d = x)
    (heOut : H.vertex e (!b) ≠ x) (hfOut : H.vertex f (!d) ≠ x)
    (hPorts : hinge e b he ≠ hinge f d hf) :
    TwoConnected (H.spliceVertex F x hinge).underlying :=
  H.spliceVertex_twoConnected_of_local F x hinge hH hF.connected hF.avoidsOne
    e f b d he hf heOut hfOut hPorts

end Flow8.SignedGraph

namespace Flow8.DevosSeed.Linkage

/-- At most one vertex survives deletion in a graph on at most two
vertices, so the avoiding-path property is automatic. -/
theorem avoidsOne_of_card_le_two {U : Type*} [Fintype U] (K : SimpleGraph U)
    (hU : Fintype.card U ≤ 2) : AvoidsOne K := by
  classical
  intro c a b ha hb
  have hab : a = b := by
    by_contra hh
    have hC : ({a,b,c} : Finset U).card = 3 := by
      simp [hh,ha,hb,Finset.card_insert_of_notMem]
    have hLe := Finset.card_le_univ (s := ({a,b,c} : Finset U))
    omega
  subst b
  exact ⟨.nil,by simp [ha.symm]⟩

end Flow8.DevosSeed.Linkage
