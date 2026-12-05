import Flow8.DevosSeed.ClaimEightChart
import Flow8.DevosSeed.StructurePaths

/-! A route through an arbitrary prescribed vertex in a two-port shore.
This lets the rectangular circuits retain the marked degree-two vertex
without requiring the original shore to be internally two-connected. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private lemma after_cross_step_mem_boundary {B : Finset E} {X : Finset V}
    {e : E} (he : e ∈ B) {b : Bool} (hn : G.vertex e b ∉ X) (hm : G.vertex e (!b) ∈ X) :
    e ∈ G.boundaryOn B X := by
  apply G.mem_boundaryOn.mpr
  refine ⟨he,?_⟩
  cases b
  · exact fun h => hn (h.symm ▸ hm)
  · exact fun h => hn (h ▸ hm)

/-- A simple path with both ends in a shore either stays within it or
has two distinct concrete crossings. -/
theorem path_confined_of_cut_at_most_one {B : Finset E} (Y : Finset V)
    {a b : V} (p : G.ActualWalk a b) (hpV : p.vertices.Nodup)
    (hp : ∀ e ∈ p.edges, e ∈ B) (ha : a ∈ Y) (hb : b ∈ Y) (e₀ : E)
    (hcut : ∀ e ∈ p.edges, e ∈ G.boundaryOn B Y → e = e₀) :
    ∀ v ∈ p.vertices, v ∈ Y := by
  intro v hv
  by_contra hvY
  obtain ⟨l,r,rfl⟩ := p.exists_splitAt hv
  obtain ⟨e,he,i,hn,hm⟩ := l.reverse.findsCrossing (· ∈ Y) hvY ha
  obtain ⟨f,hf,j,hn',hm'⟩ := r.findsCrossing (· ∈ Y) hvY hb
  have hel : e ∈ l.edges := by simpa using he
  have he' : e ∈ (l.append r).edges := by simp [hel]
  have hf' : f ∈ (l.append r).edges := by simp [hf]
  have h₀ := hcut e he' (G.after_cross_step_mem_boundary (hp e he') hn hm)
  have h₁ := hcut f hf' (G.after_cross_step_mem_boundary (hp f hf') hn' hm')
  have hE := (l.append r).edges_nodup_of_vertices_nodup hpV
  rw [edges_append,List.nodup_append'] at hE
  exact hE.2.2 hel ((h₀.trans h₁.symm).symm ▸ hf)

namespace PathOn

theorem exists_through_two_cut {B : Finset E} {X Y : Finset V}
    (hTwo : TwoConnected ((G.underlyingOn (↑B : Set E)).induce (↑X : Set V)))
    (hYX : Y ⊂ X) (hConn : G.ConnectedOn (G.edgesInside B Y) Y)
    {e₀ e₁ : E} (hcut : G.boundaryOn B Y = {e₀,e₁})
    {b₀ b₁ : Bool}
    (x : V) (hx : x ∈ Y)
    (ha : G.vertex e₀ b₀ ∈ Y) (hb : G.vertex e₁ b₁ ∈ Y) :
    ∃ p : G.PathOn B Y (G.vertex e₀ b₀) (G.vertex e₁ b₁), x ∈ p.walk.vertices := by
  classical
  let a := G.vertex e₀ b₀
  let b := G.vertex e₁ b₁
  change ∃ p : G.PathOn B Y a b, x ∈ p.walk.vertices
  let K := (G.underlyingOn (↑B : Set E)).induce (↑X : Set V)
  let inc : K →g G.underlyingOn (↑B : Set E) := ⟨Subtype.val,id⟩
  by_cases hab : a = b
  · have hxa : x = a := by
      by_contra hxa
      obtain ⟨z,hzX,hzY⟩ := (Finset.ssubset_iff_of_subset hYX.le).mp hYX
      let a' : ↥(↑X : Set V) := ⟨a,hYX.le ha⟩
      let x' : ↥(↑X : Set V) := ⟨x,hYX.le hx⟩
      let z' : ↥(↑X : Set V) := ⟨z,hzX⟩
      obtain ⟨w,hw⟩ := hTwo.avoidsOne a' z' x'
        (fun h => hzY ((show z = a from congrArg Subtype.val h).symm ▸ ha))
        (fun h => hxa (congrArg Subtype.val h))
      obtain ⟨t,htV,_,htB⟩ := G.exists_lift_supported_walk B (w.map inc)
      obtain ⟨g,hg,j,hn,hm⟩ := t.findsCrossing (· ∈ Y) hzY hx
      have hgCut := G.after_cross_step_mem_boundary (htB g hg) hn hm
      rw [hcut,Finset.mem_insert,Finset.mem_singleton] at hgCut
      have haV : a ∈ t.vertices := by
        rcases hgCut with rfl | rfl
        · exact t.end_mem_vertices_of_edge hg b₀
        · exact hab.symm ▸ t.end_mem_vertices_of_edge hg b₁
      rw [htV,SimpleGraph.Walk.support_map,List.mem_map] at haV
      obtain ⟨d,hd,hda⟩ := haV
      have hda' : d = a' := Subtype.ext (show d.val = a from hda)
      exact hw (hda' ▸ hd)
    let p : G.ActualWalk a b := (Flow8.Remaining.Data.Walk.nil (ends := G.vertex) a).cast rfl hab
    refine ⟨⟨p,by simp [p,vertices],by simp [p,edges],?_⟩,?_⟩
    · intro z hz
      have h : z = a := by simpa [p,vertices] using hz
      exact h.symm ▸ ha
    · simp [hxa,p,vertices]
  · by_cases hxa : x = a
    · obtain ⟨p⟩ := PathOn.exists_of_connected G hConn ha hb
      exact ⟨p,hxa.symm ▸ p.walk.start_mem_vertices⟩
    · by_cases hxb : x = b
      · obtain ⟨p⟩ := PathOn.exists_of_connected G hConn ha hb
        exact ⟨p,hxb.symm ▸ p.walk.end_mem_vertices⟩
      · let a' : ↥(↑X : Set V) := ⟨a,hYX.le ha⟩
        let b' : ↥(↑X : Set V) := ⟨b,hYX.le hb⟩
        let x' : ↥(↑X : Set V) := ⟨x,hYX.le hx⟩
        obtain ⟨w,hw,hxw⟩ := path_through_vertex K hTwo
          (show a' ≠ b' from fun h => hab (congrArg Subtype.val h)) x'
        obtain ⟨p,hpV,_,hpB⟩ := G.exists_lift_supported_walk B (w.map inc)
        have hpND : p.vertices.Nodup := hpV ▸ (hw.map Subtype.val_injective).support_nodup
        have hxp : x ∈ p.vertices := by rw [hpV,Walk.support_map]; exact List.mem_map_of_mem hxw
        obtain ⟨l,r,rfl⟩ := p.exists_splitAt hxp
        have hlN := l.append_left_vertices_nodup r hpND
        have hrN := l.append_right_vertices_nodup r hpND
        have hbL : b ∉ l.vertices := fun h => hxb ((l.append_common_eq_of_nodup r hpND b h r.end_mem_vertices).symm)
        have haR : a ∉ r.vertices := fun h => hxa ((l.append_common_eq_of_nodup r hpND a l.start_mem_vertices h).symm)
        have hLC (e : E) (he : e ∈ l.edges) (hC : e ∈ G.boundaryOn B Y) : e = e₀ := by
          rw [hcut,Finset.mem_insert,Finset.mem_singleton] at hC
          apply hC.resolve_right
          intro he'
          subst e
          exact hbL (l.end_mem_vertices_of_edge he b₁)
        have hRC (e : E) (he : e ∈ r.edges) (hC : e ∈ G.boundaryOn B Y) : e = e₁ := by
          rw [hcut,Finset.mem_insert,Finset.mem_singleton] at hC
          apply hC.resolve_left
          intro he'
          subst e
          exact haR (r.end_mem_vertices_of_edge he b₀)
        have hlC := G.path_confined_of_cut_at_most_one Y l hlN
          (fun e he => hpB e (by simp [he])) ha hx e₀ hLC
        have hrC := G.path_confined_of_cut_at_most_one Y r hrN
          (fun e he => hpB e (by simp [he])) hx hb e₁ hRC
        exact ⟨⟨l.append r,hpND,hpB,fun z hz => ((mem_vertices_append l r z).mp hz).elim (hlC z) (hrC z)⟩,hxp⟩

end PathOn

end Flow8.SignedGraph
