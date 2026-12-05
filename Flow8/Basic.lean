import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Prod

/-! Signed graphs represented by individual edge ends. In particular, loops have
both ends at the same vertex, and parallel edges remain distinct. -/

namespace Flow8

abbrev Incidence (E : Type*) := E × Bool

def InRange (k : ℕ) (x : ℤ) : Prop := 0 < x.natAbs ∧ x.natAbs < k

def Light (x : ℤ) : Prop := x.natAbs = 2 ∨ x.natAbs = 4

def Heavy (x : ℤ) : Prop := x.natAbs = 6

structure SignedGraph (V E : Type*) where
  vertex : E → Bool → V
  outward : E → Bool → Bool

namespace SignedGraph

variable {V E : Type*} (G : SignedGraph V E)

def sign (e : E) (h : Bool) : ℤ := if G.outward e h then 1 else -1

def negative (e : E) : Prop := G.outward e false = G.outward e true

def atVertex (a : Incidence E) : V := G.vertex a.1 a.2

def other (a : Incidence E) : Incidence E := (a.1, !a.2)

lemma sign_eq (e : E) (h : Bool) : G.sign e h = 1 ∨ G.sign e h = -1 := by
  unfold sign
  split <;> simp

lemma sign_mul_self (e : E) (h : Bool) : G.sign e h * G.sign e h = 1 := by
  rcases G.sign_eq e h with hs | hs <;> simp [hs]

def contrib (x : E → ℤ) (e : E) (h : Bool) : ℤ := G.sign e h * x e

section Finite

variable [Fintype E] [DecidableEq V]

def net (x : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if G.vertex e false = v then G.contrib x e false else 0) +
    (if G.vertex e true = v then G.contrib x e true else 0))

def IsFlow (x : E → ℤ) : Prop := ∀ v, G.net x v = 0

def FlowAdmissible : Prop := ∃ x, G.IsFlow x ∧ ∀ e, x e ≠ 0

def HasFlow (k : ℕ) : Prop := ∃ x, G.IsFlow x ∧ ∀ e, InRange k (x e)

def degree (v : V) : ℕ := (Finset.univ.filter fun a : Incidence E => G.atVertex a = v).card

def Cubic : Prop := ∀ v, G.degree v = 3

noncomputable def boundary (S : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter fun e => (G.vertex e false ∈ S) ≠ (G.vertex e true ∈ S)

def Adj (u v : V) : Prop := u ≠ v ∧ ∃ e h, G.vertex e h = u ∧ G.vertex e (!h) = v

def underlying : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨by
    intro u v ⟨hne, e, h, hu, hv⟩
    exact ⟨hne.symm, e, !h, hv, by simpa using hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connected cuts are not needed in this definition. For a connected multigraph,
    the statement is equivalent to edge-connectivity at least three. -/
def ThreeEdgeConnected [Fintype V] : Prop :=
  G.underlying.Connected ∧ ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    3 ≤ (G.boundary S).card

def LocalFlow (S : Set V) (k : ℕ) (x : E → ℤ) : Prop :=
  (∀ v ∈ S, G.net x v = 0) ∧
  (∀ e, (∃ h, G.vertex e h ∈ S) → InRange k (x e))

end Finite
end SignedGraph
end Flow8
