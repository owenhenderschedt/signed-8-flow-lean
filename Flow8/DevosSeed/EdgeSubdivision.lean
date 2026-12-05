import Flow8.DevosSeed.SignedRim

/-! A concrete edge subdivision, keeping all old edge identities.
Because the new edge is positive, signs on every old path are preserved. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E W J : Type*} [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq V] [DecidableEq W]
variable (G : SignedGraph V E) (H : SignedGraph W J)

/-- Split the selected incidence of an edge; no other incidence changes. -/
structure EdgeSubdivision where
  vert : V ↪ W
  edge : E ↪ J
  cut : E
  side : Bool
  mid : W
  extra : J
  extraSide : Bool
  mid_fresh : ∀ v, vert v ≠ mid
  extra_fresh : ∀ f, edge f ≠ extra
  vert_cover : ∀ w, w = mid ∨ ∃ v, vert v = w
  edge_cover : ∀ e, e = extra ∨ ∃ f, edge f = e
  old_end : ∀ f b, H.vertex (edge f) b =
    if f = cut ∧ b = side then mid else vert (G.vertex f b)
  extra_end_old : H.vertex extra extraSide = vert (G.vertex cut side)
  extra_end_mid : H.vertex extra (!extraSide) = mid
  old_sign : ∀ f b, H.outward (edge f) b = G.outward f b
  extra_positive : ¬ H.negative extra
  degree_keep : ∀ v, H.degree (vert v) = G.degree v
  degree_mid : H.degree mid = 2

end Flow8.SignedGraph
