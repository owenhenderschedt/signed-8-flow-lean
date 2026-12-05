import Flow8.DevosSeed.LLZCoreFibres
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A connected selection consisting entirely of concrete bridges has
one fewer edge than vertices. Loops and parallel edges cannot be bridges,
so forgetting edge identities in this special case preserves the count. -/
namespace Flow8.SignedGraph

open SimpleGraph
set_option linter.unusedSectionVars false
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem card_add_one_of_connected_all_bridges {B : Finset E} {S : Finset V}
    (hBS : B ⊆ G.edgesInside B S) (hConn : G.ConnectedOn B S)
    (hNo : ∀ e ∈ B, ¬ (G.underlyingOn (↑(B.erase e) : Set E)).Reachable
      (G.vertex e false) (G.vertex e true)) :
    B.card + 1 = S.card := by
  classical
  let hEnds (e : E) (he : e ∈ B) (b : Bool) : G.vertex e b ∈ S := by
    have h := (G.mem_edgesInside.mp (hBS he)).2
    cases b
    · exact h.1
    · exact h.2
  let K := G.selectedGraph B S hEnds
  let H := K.underlying
  have hBell (e : ↥B) : K.vertex e false ≠ K.vertex e true := by
    intro h
    apply hNo e.val e.property
    rw [show G.vertex e.val false = G.vertex e.val true from congrArg Subtype.val h]
  have hH : H.Connected := by
    dsimp [H,K]
    rw [G.underlying_selectedGraph]
    exact hConn
  have hTree : H.IsTree := by
    apply SimpleGraph.isTree_iff_minimal_connected.mpr
    refine ⟨hH,?_⟩
    intro L hL hLH x y hxy
    by_contra hn
    obtain ⟨_,e,b,hx,hy⟩ := hxy
    have hLnot : ¬ L.Adj (K.vertex e false) (K.vertex e true) := by
      cases b
      · exact fun h => hn (hx ▸ hy ▸ h)
      · exact fun h => hn (hx ▸ hy ▸ h.symm)
    let φ : L →g (G.underlyingOn (↑(B.erase e.val) : Set E)) :=
      { toFun := Subtype.val
        map_rel' := by
          intro a c hac
          obtain ⟨hne,f,i,ha,hc⟩ := hLH hac
          have hF : f ≠ e := by
            intro heq
            subst f
            apply hLnot
            cases i
            · exact ha.symm ▸ hc.symm ▸ hac
            · exact hc.symm ▸ ha.symm ▸ hac.symm
          exact ⟨fun hh => hne (Subtype.ext hh),f.val,
            Finset.mem_erase.mpr ⟨fun h => hF (Subtype.ext h),f.property⟩,i,
            congrArg Subtype.val ha,congrArg Subtype.val hc⟩ }
    exact hNo e.val e.property ((hL.preconnected (K.vertex e false) (K.vertex e true)).map φ)
  have hcard : H.edgeFinset.card = B.card := by
    symm
    apply Finset.card_bij (fun (e : E) he => K.unorderedEnds ⟨e,he⟩)
    · intro e he
      apply SimpleGraph.mem_edgeFinset.mpr
      show H.Adj (K.vertex ⟨e,he⟩ false) (K.vertex ⟨e,he⟩ true)
      exact ⟨hBell ⟨e,he⟩,⟨e,he⟩,false,rfl,rfl⟩
    · intro e he f hf hEq
      by_contra hn
      apply hNo e he
      have hh : f ∈ B.erase e := Finset.mem_erase.mpr ⟨fun h => hn h.symm,hf⟩
      have hS := Sym2.eq_iff.mp hEq
      rcases hS with h | h
      · have h₀ : G.vertex e false = G.vertex f false := congrArg Subtype.val h.1
        have h₁ : G.vertex e true = G.vertex f true := congrArg Subtype.val h.2
        rw [h₀,h₁]
        exact G.reachable_step_of_mem (B.erase e) f hh false
      · have h₀ : G.vertex e false = G.vertex f true := congrArg Subtype.val h.1
        have h₁ : G.vertex e true = G.vertex f false := congrArg Subtype.val h.2
        rw [h₀,h₁]
        exact G.reachable_step_of_mem (B.erase e) f hh true
    · intro z hz
      induction z using Sym2.inductionOn
      rename_i x y
      obtain ⟨_,e,b,hx,hy⟩ := SimpleGraph.mem_edgeFinset.mp hz
      refine ⟨e.val,e.property,?_⟩
      cases b
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hx,hy⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hy,hx⟩)
  simpa [hcard] using hTree.card_edgeFinset

end Flow8.SignedGraph
