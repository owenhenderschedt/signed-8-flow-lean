import Flow8.RemainingLocal

namespace Flow8.SignedGraph

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E) (S : Finset V)

private def lightLightRoles : PEmpty.{u+1} ⊕ (PUnit.{u+1} ⊕ PUnit.{u+1}) ≃ Bool where
  toFun
    | .inl e => e.elim
    | .inr (.inl _) => true
    | .inr (.inr _) => false
  invFun
    | false => .inr (.inr PUnit.unit)
    | true => .inr (.inl PUnit.unit)
  left_inv := by
    rintro (e | (x | x))
    · exact e.elim
    · cases x; rfl
    · cases x; rfl
  right_inv := by intro b; cases b <;> rfl

/-- With two boundary edges and every nonempty proper subshore having cut
size at least three, either port may be prescribed any light value and the
other port still receives a light value. The properness requirement is
essential here because the whole piece has only two ports. -/
theorem local_extension_light_light
    (hDevos : DeVosBalancedSix.{u})
    (hconn : (G.leftShoreGraph S).underlying.Connected)
    (hcut : ∀ X : Finset V, X.Nonempty → X ⊂ S → 3 ≤ (G.boundary X).card)
    (p : Bool ≃ G.Ports S) (s : ℤ) (hs : Light s) :
    ∃ x : E → ℤ, G.LocalFlow (↑S : Set V) 8 x ∧
      x (p false).val = s ∧ Light (x (p true).val) := by
  classical
  let π := lightLightRoles.trans p
  have hsize : 2 ≤ Fintype.card PUnit.{u+1} + Fintype.card PUnit.{u+1} := by simp
  let A := G.remainingData S π (fun _ => s) (fun _ => 0) (fun _ => false)
  let paths : A.Routes :=
    ⟨PEmpty.elim, fun a => a.elim, fun a => a.elim, fun {a} => a.elim⟩
  obtain ⟨x,hx,_,hL,hD⟩ :=
    G.local_remaining_extension S π (fun _ => s) hDevos hconn hcut hsize (fun _ => hs) paths
  exact ⟨x, hx, hD PUnit.unit, hL PUnit.unit⟩

end Flow8.SignedGraph
