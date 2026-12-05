import Flow8.ShoreBridge
import Flow8.TwoShoreNormalize
import Flow8.Pinned
import Flow8.GlobalReduction

namespace Flow8.SignedGraph

variable {V E : Type*} (G : SignedGraph V E)

/-- Reverse every edge end at a vertex with switch label -1. -/
def switchBy (s : V → ℤ) : SignedGraph V E where
  vertex := G.vertex
  outward e b := if s (G.vertex e b) = -1 then !G.outward e b else G.outward e b

lemma sign_switchBy (s : V → ℤ) (hu : ∀ v, s v = 1 ∨ s v = -1) (e : E) (b : Bool) :
    (G.switchBy s).sign e b = s (G.vertex e b) * G.sign e b := by
  rcases hu (G.vertex e b) with h | h <;>
    cases ho : G.outward e b <;> simp [switchBy, sign, h, ho]

variable [Fintype E] [DecidableEq V]

lemma boundary_switchBy (s : V → ℤ) (S : Finset V) :
    (G.switchBy s).boundary S = G.boundary S := rfl

lemma net_switchBy (s : V → ℤ) (hu : ∀ v, s v = 1 ∨ s v = -1) (x : E → ℤ) (v : V) :
    (G.switchBy s).net x v = s v * G.net x v := by
  unfold net
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  change ((if G.vertex e false = v then (G.switchBy s).contrib x e false else 0) +
    (if G.vertex e true = v then (G.switchBy s).contrib x e true else 0)) = _
  simp only [contrib, G.sign_switchBy s hu, mul_add, mul_ite, mul_zero, mul_assoc]
  split <;> split <;> simp_all

lemma isFlow_switchBy_iff (s : V → ℤ) (hu : ∀ v, s v = 1 ∨ s v = -1) (x : E → ℤ) :
    (G.switchBy s).IsFlow x ↔ G.IsFlow x := by
  unfold IsFlow
  simp only [G.net_switchBy s hu]
  constructor
  · intro hx v
    have h := hx v
    rcases hu v with h' | h' <;> simp_all
  · intro hx v
    simp [hx v]

omit [Fintype E] [DecidableEq V] in
lemma switchBy_not_negative [Fintype V] (s : V → ℤ)
    (hs : G.SwitchesPositive Finset.univ s) (e : E) :
    ¬ (G.switchBy s).negative e := by
  intro hn
  have hU (v : V) : s v = 1 ∨ s v = -1 := hs.1 v (Finset.mem_univ _)
  have hz := hs.2 e (Finset.mem_univ _) (Finset.mem_univ _)
  rw [← G.sign_switchBy s hU, ← G.sign_switchBy s hU] at hz
  have hsame : (G.switchBy s).sign e false = (G.switchBy s).sign e true := by
    unfold sign
    rw [hn]
  rw [hsame] at hz
  rcases (G.switchBy s).sign_eq e true with h | h <;> omega

end Flow8.SignedGraph

namespace Flow8

universe u

def PositiveBridgelessAdmissible : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    (∀ e, ¬ G.negative e) → (∀ S, (G.boundary S).card ≠ 1) → G.FlowAdmissible

def PositiveTripleOfEight : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    (∀ e, ¬ G.negative e) → G.HasFlow 8 → ∃ f, G.IsTripleCover f

namespace SignedGraph

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- A connected balanced shore of a two-edge cut can be suppressed in an
induction on the number of vertices. The positive completion restores the
shore with the integer value at the cap edge fixed by the smaller graph. -/
private theorem eight_of_balanced_twoShore_core
    (triple : ∀ (W J : Type u) [Fintype W] [Fintype J] [DecidableEq W] (K : SignedGraph W J),
      Fintype.card W < Fintype.card V → K.Cubic → (∀ e, ¬ K.negative e) →
      (∀ T, (K.boundary T).card ≠ 1) → ∃ f, K.IsTripleCover f)
    (ih : SmallerCubicEight.{u} (Fintype.card V))
    (hcubic : G.Cubic) (hA : G.FlowAdmissible)
    (S : Finset V) (hnon : S.Nonempty) (hconn : (G.induced S).Connected)
    (hsize : (G.boundary S).card = 2) (s : V → ℤ) (hs : G.SwitchesPositive S s) :
    G.HasFlow 8 := by
  classical
  let X := G.presentTwoShore S hsize
  let l : LeftShore S → ℤ := fun v => s v.val
  have hB : X.left.SwitchesPositive Finset.univ l := G.switchesPositive_leftShoreGraph S s hs
  have hLC : X.left.underlying.Connected := by
    change (G.leftShoreGraph S).underlying.Connected
    rwa [G.underlying_leftShoreGraph]
  have hXA : X.graph.FlowAdmissible := (G.admissible_presentTwoShore_iff S hsize).mpr hA
  have hXC : X.graph.Cubic := (G.cubic_presentTwoShore_iff S hsize).mpr hcubic
  obtain ⟨flip, hrel⟩ := X.balanced_left_ports l hB
  let L := TwoShore.cap X.left X.lport X.lout flip
  let R := TwoShore.cap X.right X.rport X.rout flip
  obtain ⟨b, hbflow, hb8⟩ := ih _ _ R (rightShore_card_lt S hnon)
    (X.cubic_cap_right hXC flip) (X.admissible_cap_right flip hXA hrel)
  have hLS : L.SwitchesPositive Finset.univ l := X.cap_left_switchesPositive hXA hB flip hrel
  have hLBl : ∀ S, (L.boundary S).card ≠ 1 := X.cap_left_bridgeless hLC hXA hB flip
  have hpositive : ∀ e, ¬ (L.switchBy l).negative e := L.switchBy_not_negative l hLS
  have hproper : S ≠ Finset.univ := by
    intro h
    simp [h, boundary] at hsize
  have hsmall : Fintype.card (LeftShore S) < Fintype.card V := by
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra! hn
      exact hproper (Finset.eq_univ_of_forall hn)
    exact Fintype.card_subtype_lt hv
  have hLC : (L.switchBy l).Cubic := by
    intro v
    change L.degree v = 3
    exact (X.degree_cap_left flip v).trans (hXC (.inl v))
  obtain ⟨q, hq⟩ := triple _ _ (L.switchBy l) hsmall hLC hpositive
    (fun T => (L.boundary_switchBy l T).symm ▸ hLBl T)
  obtain ⟨a, haflow, ha8, hpin⟩ := (L.switchBy l).pinned_eight_of_triple hpositive hq none
    (b none) (hb8 none)
  have ha : L.IsFlow a := (L.isFlow_switchBy_iff l (fun v => hLS.1 v (Finset.mem_univ _)) a).mp haflow
  exact (G.hasFlow_presentTwoShore_iff S hsize 8).mp (X.flow_of_caps flip 8 a b ha hbflow ha8 hb8 hpin)

theorem eight_of_balanced_twoShore (jaeger : JaegerTripleCover.{u})
    (ih : SmallerCubicEight.{u} (Fintype.card V))
    (hcubic : G.Cubic) (hA : G.FlowAdmissible)
    (S : Finset V) (hnon : S.Nonempty) (hconn : (G.induced S).Connected)
    (hsize : (G.boundary S).card = 2) (s : V → ℤ) (hs : G.SwitchesPositive S s) :
    G.HasFlow 8 :=
  G.eight_of_balanced_twoShore_core
    (fun W J _ _ _ K _ _ hk hb => jaeger W J K hk hb)
    ih hcubic hA S hnon hconn hsize s hs

/-- The same reduction can obtain the triple from the induction hypothesis
    on the positive completion, without assuming Jaeger's theorem. -/
theorem eight_of_balanced_twoShore_of_eight
    (hAdmissible : PositiveBridgelessAdmissible.{u})
    (hTriple : PositiveTripleOfEight.{u})
    (ih : SmallerCubicEight.{u} (Fintype.card V))
    (hcubic : G.Cubic) (hA : G.FlowAdmissible)
    (S : Finset V) (hnon : S.Nonempty) (hconn : (G.induced S).Connected)
    (hsize : (G.boundary S).card = 2) (s : V → ℤ) (hs : G.SwitchesPositive S s) :
    G.HasFlow 8 :=
  G.eight_of_balanced_twoShore_core
    (fun W J _ _ _ K hsmall hCub hk hb =>
      hTriple W J K hk (ih W J K hsmall hCub (hAdmissible W J K hk hb)))
    ih hcubic hA S hnon hconn hsize s hs

end SignedGraph
end Flow8
