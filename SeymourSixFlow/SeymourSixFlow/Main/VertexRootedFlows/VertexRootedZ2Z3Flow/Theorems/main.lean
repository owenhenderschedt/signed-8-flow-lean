-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_parallel_contraction_data
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_path_selection
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_path_union_data
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_isTwoEdgeConnected
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertexSet_ncard_lt
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertex_mem
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isAFlow_add
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isAFlow_neg
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isNowhereZero_neg
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.oneEdgeCut_contraction_data
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.oneEdgeCut_flow_combine
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.oneEdgeCut_partition
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.parallelSet_extend_nonzero
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.parallelSet_extend_nonzero_of_flow
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.parallelSet_extend_zero
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.pathUnion_extend_one
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, if IsTwoEdgeConnected(G),
then for every vertex u ∈ G.toGraph.vertexSet there exists a function f : β → (ZMod 2 × ZMod 3) such
that:

- IsAFlow(G, f);
- IsNowhereZero(G, f);
- the support of the first coordinate is disjoint from the edges incident with u:
  incidentEdges(G, u) ∩ support(fun e ↦ (f(e)).1) = ∅.

Equivalently, G has a nowhere-zero flow with values in the direct product ZMod 2 × ZMod 3 whose ZMod
2 coordinate vanishes on every edge incident with the chosen root u.
-/
theorem main {α β : Type*}
    (G : FiniteDirectedMultigraph α β)
    (hG : IsTwoEdgeConnected G)
    (u : α) (hu : u ∈ G.toGraph.vertexSet) :
    ∃ f : β → ZMod 2 × ZMod 3,
      IsAFlow G f ∧
        IsNowhereZero G f ∧
        incidentEdges G u ∩ support (fun e => (f e).1) = ∅ := by
  classical
  induction hcard : G.toGraph.vertexSet.ncard using Nat.strong_induction_on
      generalizing α β G u hG hu with
    | h n ih =>
        let α' := α
        let β' := β
        let G' := G
        let u' := u
        have hn : G'.toGraph.vertexSet.ncard = n := by
          simpa [G'] using hcard
        have hG' : IsTwoEdgeConnected G' := by
          simpa [G'] using hG
        have hu' : u' ∈ G'.toGraph.vertexSet := by
          simpa [G', u'] using hu
        by_cases hn0 : n = 0
        · have hpos : 0 < G'.toGraph.vertexSet.ncard :=
            (Set.ncard_pos G'.vertexSet_finite).2 ⟨u', hu'⟩
          omega
        by_cases hn1 : n = 1
        · have hsingleton : G'.toGraph.vertexSet = {u'} := by
            have hncard : G'.toGraph.vertexSet.ncard = 1 := hn.trans hn1
            rcases (Set.ncard_eq_one.mp hncard) with ⟨v, hv⟩
            have hvu : v = u' := by
              have : u' ∈ ({v} : Set α') := by simpa [← hv] using hu'
              simpa using this.symm
            simpa [hvu] using hv
          have hends : ∀ e ∈ G'.toGraph.edgeSet,
              G'.source e = u' ∧ G'.target e = u' := by
            intro e he
            have hlink := G'.isLink_source_target e he
            have hs : G'.source e ∈ G'.toGraph.vertexSet := hlink.left_mem
            have ht : G'.target e ∈ G'.toGraph.vertexSet := hlink.right_mem
            rw [hsingleton] at hs ht
            exact ⟨by simpa using hs, by simpa using ht⟩
          have hstars : ∀ v : α', outStar G' v = inStar G' v := by
            intro v
            ext e
            rw [mem_outStar, mem_inStar]
            constructor
            · rintro ⟨he, hsource⟩
              refine ⟨he, ?_⟩
              calc
                G'.target e = u' := (hends e he).2
                _ = G'.source e := (hends e he).1.symm
                _ = v := hsource
            · rintro ⟨he, htarget⟩
              refine ⟨he, ?_⟩
              calc
                G'.source e = u' := (hends e he).1
                _ = G'.target e := (hends e he).2.symm
                _ = v := htarget
          refine ⟨(fun _ => (0, 1)), ?_, ?_, ?_⟩
          · unfold IsAFlow
            intro v
            have hfin_eq :
                (finite_outStar G' v).toFinset =
                  (finite_inStar G' v).toFinset := by
              ext e
              simp only [Set.Finite.mem_toFinset]
              rw [hstars v]
            rw [hfin_eq]
          · unfold IsNowhereZero
            intro hz
            rcases hz with ⟨e, he, heq⟩
            have hsecond := congrArg Prod.snd heq
            simp at hsecond
          · simp [support]
        · have hn2 : 2 ≤ n := by omega
          have hsize : 1 < G'.toGraph.vertexSet.ncard := by omega
          by_cases hcut_exists : ∃ e : β', IsOneEdgeCut (deleteVertex G' u') e
          · rcases hcut_exists with ⟨e, hecut⟩
            rcases oneEdgeCut_contraction_data G' u' e hG' hu' hecut with
              ⟨V1, V2, E1, E2, hV1, hV2, hVdisj, hVunion, hcut_eq, he,
                hEunion, hEdisj, hE1ends, hE2ends,
                ⟨w1, w2, hw1eq, hw2eq, hQ1, hQ2, hlt1, hlt2,
                  hw1, hw2, he1, he2⟩⟩
            have hQ1lt :
                (contractEdgeSet G' E1).toGraph.vertexSet.ncard < n := by
              rw [← hn]
              exact hlt1
            have hQ2lt :
                (contractEdgeSet G' E2).toGraph.vertexSet.ncard < n := by
              rw [← hn]
              exact hlt2
            have hIH1 := ih _ hQ1lt (G := contractEdgeSet G' E1)
              (u := w1.1) hQ1 w1.2 rfl
            have hIH2 := ih _ hQ2lt (G := contractEdgeSet G' E2)
              (u := w2.1) hQ2 w2.2 rfl
            rcases hIH1 with ⟨F1, hF1, hF1nz, hF1root⟩
            rcases hIH2 with ⟨F2, hF2, hF2nz, hF2root⟩
            let a1 : β' → ZMod 2 := fun d => (F1 d).1
            let b1 : β' → ZMod 3 := fun d => (F1 d).2
            let a2 : β' → ZMod 2 := fun d => (F2 d).1
            let b2 : β' → ZMod 3 := fun d => (F2 d).2
            have hF1' : IsAFlow (contractEdgeSet G' E1)
                (fun d => (a1 d, b1 d)) := by
              simpa [a1, b1] using hF1
            have hF2' : IsAFlow (contractEdgeSet G' E2)
                (fun d => (a2 d, b2 d)) := by
              simpa [a2, b2] using hF2
            have hF1nz' : IsNowhereZero (contractEdgeSet G' E1)
                (fun d => (a1 d, b1 d)) := by
              simpa [a1, b1] using hF1nz
            have hF2nz' : IsNowhereZero (contractEdgeSet G' E2)
                (fun d => (a2 d, b2 d)) := by
              simpa [a2, b2] using hF2nz
            have hF1root' :
                incidentEdges (contractEdgeSet G' E1) w1.1 ∩
                    support a1 = ∅ := by
              simpa [a1] using hF1root
            have hF2root' :
                incidentEdges (contractEdgeSet G' E2) w2.1 ∩
                    support a2 = ∅ := by
              simpa [a2] using hF2root
            have ha1e : a1 e = 0 := by
              by_contra hne
              have hbad : e ∈ incidentEdges (contractEdgeSet G' E1) w1.1 ∩
                  support a1 := by
                refine ⟨he1.2, ?_⟩
                exact hne
              rw [hF1root'] at hbad
              exact hbad
            have ha2e : a2 e = 0 := by
              by_contra hne
              have hbad : e ∈ incidentEdges (contractEdgeSet G' E2) w2.1 ∩
                  support a2 := by
                refine ⟨he2.2, ?_⟩
                exact hne
              rw [hF2root'] at hbad
              exact hbad
            have hb1e : b1 e ≠ 0 := by
              intro hzero
              apply hF1nz'
              exact ⟨e, he1.1, by simp [ha1e, hzero]⟩
            have hb2e : b2 e ≠ 0 := by
              intro hzero
              apply hF2nz'
              exact ⟨e, he2.1, by simp [ha2e, hzero]⟩
            have hbalign : b1 e = b2 e ∨ b1 e = -b2 e := by
              have hZMod3 : ∀ (a b : ZMod 3), a ≠ 0 → b ≠ 0 →
                  a = b ∨ a = -b := by decide
              exact hZMod3 (b1 e) (b2 e) hb1e hb2e
            rcases hbalign with hbalign | hbalign
            · have hcombine := oneEdgeCut_flow_combine G' u' e he hecut V1 V2 hV1 hV2
                hVdisj hVunion hcut_eq E1 E2 hEunion hEdisj hE1ends hE2ends
                w1 w2 hw1 hw2 he1 he2 a1 b1 a2 b2 hF1' hF2' hF1nz' hF2nz'
                hF1root' hF2root' (ha1e.trans ha2e.symm) hbalign
              rcases hcombine with ⟨F, hflow, hnz, hroot, hE1, hE2,
                he1F, he2F⟩
              exact ⟨F, hflow, hnz, hroot⟩
            · have hF2neg :
                  IsAFlow (contractEdgeSet G' E2)
                    (fun d => (-a2 d, -b2 d)) := by
                simpa using
                  (isAFlow_neg (contractEdgeSet G' E2)
                    (fun d => (a2 d, b2 d)) hF2')
              have hF2nzneg :
                  IsNowhereZero (contractEdgeSet G' E2)
                    (fun d => (-a2 d, -b2 d)) := by
                simpa using
                  (isNowhereZero_neg (contractEdgeSet G' E2)
                    (fun d => (a2 d, b2 d)) hF2nz')
              have hF2rootneg :
                  incidentEdges (contractEdgeSet G' E2) w2.1 ∩
                    support (fun d => -a2 d) = ∅ := by
                simpa [support] using hF2root'
              have hcombine := oneEdgeCut_flow_combine G' u' e he hecut V1 V2 hV1 hV2
                hVdisj hVunion hcut_eq E1 E2 hEunion hEdisj hE1ends hE2ends
                w1 w2 hw1 hw2 he1 he2 a1 b1
                (fun d => -a2 d) (fun d => -b2 d) hF1' hF2neg hF1nz'
                hF2nzneg hF1root' hF2rootneg
                (by simpa using ha1e.trans ha2e.symm) hbalign
              rcases hcombine with ⟨F, hflow, hnz, hroot, hE1, hE2,
                he1F, he2F⟩
              exact ⟨F, hflow, hnz, hroot⟩
          · have hno_cut : ∀ d : β', ¬ IsOneEdgeCut (deleteVertex G' u') d := by
              intro d hd
              exact hcut_exists ⟨d, hd⟩
            rcases bridgeFree_path_selection G' u' hG' hu' hsize hno_cut with
              ⟨e1, e2, x, x', R, P, P', he12, he1, he2, hlink1, hlink2,
                hx, hx', hRhead, hRlast, hPhead, hPlast, hP'head, hP'last,
                hdisj, hP_nodup, hP'_nodup⟩
            let H : Set β' := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
            let U : Set α' := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
            let G1 := contractEdgeSet G' H
            let u1 := identifyEndsMap G' H u'
            have hunion := bridgeFree_path_union_data G' u' hG' hu' e1 e2 x x'
              R P P' he12 he1 he2 hlink1 hlink2 hx hx' hRhead hRlast hPhead
              hPlast hP'head hP'last hdisj hP_nodup hP'_nodup
            dsimp only at hunion
            rcases hunion with
              ⟨w, hw, hHfinite, hUfinite, hxU, hx'U, hUdel, hdelG, huU,
                hHedge, hHends, hHclosed, hHroot, hparity, hset_even, hfiber,
                hu1ne, hu1mem, hG1conn, hG1le⟩
            have hpar := bridgeFree_parallel_contraction_data G' u' hG' hu' e1 e2
              x x' R P P' he12 he1 he2 hlink1 hlink2 hx hx' hRhead hRlast
              hPhead hPlast hP'head hP'last hdisj (by
                exact ⟨w, hw, hHfinite, hUfinite, hxU, hx'U, hUdel, hdelG,
                  huU, hHedge, hHends, hHclosed, hHroot, hparity, hfiber,
                  hu1ne, hu1mem, hG1conn, hG1le⟩)
            dsimp only at hpar
            rcases hpar with
              ⟨wpar, hwpar, hu1mem', hu1ne', hSnonempty, hSsubGH,
                hSsubG1, he12S, hSlink, hSparallel, hG2edge, hq_u, hq_w,
                hfiberS, hu2mem, hG2conn, hG2ltG1, hG1le', hG2ltG,
                hstarsOuter, hstarsInner⟩
            let S : Set β' :=
              {e : β' | e ∈ G'.toGraph.edgeSet ∧
                ∃ v ∈ U, G'.toGraph.IsLink e u' v}
            let G2 := contractEdgeSet G1 S
            let u2 := identifyEndsMap G1 S u1
            have hcontract_witness :
                ∃ e ∈ S, ∃ a b,
                  a ≠ b ∧ e ∈ G1.toGraph.edgeSet ∧
                    G1.toGraph.IsLink e a b := by
              refine ⟨e1, he12S.2.1, u1, wpar.1, hu1ne',
                hSsubG1 he12S.2.1, hSlink e1 he12S.2.1⟩
            have hG2conn_direct : IsTwoEdgeConnected G2 :=
              contract_isTwoEdgeConnected G1 S hG1conn
            have hu2mem_direct : u2 ∈ G2.toGraph.vertexSet :=
              contract_vertex_mem G1 S u1 hu1mem'
            have hG2lt_direct :
                G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard :=
              contract_vertexSet_ncard_lt G1 S hcontract_witness
            have hG2lt : G2.toGraph.vertexSet.ncard < n := by
              calc
                G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard :=
                  hG2lt_direct
                _ ≤ G'.toGraph.vertexSet.ncard := hG1le'
                _ = n := hn
            have hIH2 := ih _ hG2lt (G := G2) (u := u2)
              hG2conn_direct hu2mem_direct rfl
            rcases hIH2 with ⟨F2, hF2, hF2nz, hF2root⟩
            let a2 : β' → ZMod 2 := fun d => (F2 d).1
            let b2 : β' → ZMod 3 := fun d => (F2 d).2
            have hF2a : IsAFlow G2 a2 := by
              unfold IsAFlow at hF2 ⊢
              intro v
              simpa only [Prod.fst_sum] using congrArg Prod.fst (hF2 v)
            have hF2b : IsAFlow G2 b2 := by
              unfold IsAFlow at hF2 ⊢
              intro v
              simpa only [Prod.snd_sum] using congrArg Prod.snd (hF2 v)
            have hF2root' :
                incidentEdges G2 u2 ∩ support a2 = ∅ := by
              simpa [a2] using hF2root
            have hBext : ∃ b1 : β' → ZMod 3,
                (∀ d ∈ G1.toGraph.edgeSet \ S, b1 d = b2 d) ∧
                  IsAFlow G1 b1 ∧ S ⊆ support b1 := by
              by_cases hb3 : IsNowhereZero G2 b2
              · rcases parallelSet_extend_nonzero G1 S hSparallel b2 hF2b hb3 with
                  ⟨b1, hb1_agree, hb1_flow, hS_support, hb1_nz⟩
                exact ⟨b1, hb1_agree, hb1_flow, hS_support⟩
              · exact parallelSet_extend_nonzero_of_flow G1 S hSparallel b2 hF2b
            obtain ⟨b1, hb1_agree, hb1_flow, hS_support⟩ := hBext
            have hS_edges : S ⊆ G1.toGraph.edgeSet := hSsubG1
            have hquot : identifyEndsMap G1 S wpar.1 =
                identifyEndsMap G1 S u1 := hq_w.trans hq_u.symm
            have hroot_u1 : incidentEdges G2 (identifyEndsMap G1 S u1) ∩
                support a2 = ∅ := by
              simpa [u2, hq_u, a2] using hF2root
            obtain ⟨a1, hS_zero, ha1_agree, ha1_flow, ha1_root_u,
              ha1_root_w⟩ :=
              parallelSet_extend_zero G1 S u1 wpar.1 hu1ne' hS_edges
                hSparallel hSlink hquot a2 hF2a hroot_u1
            have hU_nonempty : U.Nonempty := ⟨x, hxU⟩
            have hfiber_U : ∀ v ∈ U,
                identifyEndsMap G' H v = w.1 := by
              intro v hv
              exact (hfiber v).2 hv
            have hww : wpar.1 = w.1 := hwpar.trans hw.symm
            have ha1_root_w' : incidentEdges G1 w.1 ∩ support a1 = ∅ := by
              simpa [hww] using ha1_root_w
            have hset_even' : ∀ v ∈ U,
                Even
                  ((H ∩ {e : β' | G'.source e = v}).ncard +
                    (H ∩ {e : β' | G'.target e = v}).ncard) := by
              intro v hv
              exact hset_even v
            let aG : β' → ZMod 2 := fun d =>
              if d ∈ H then (1 : ZMod 2) else a1 d
            have hpath := pathUnion_extend_one G' u' U H hU_nonempty huU
              hHedge hHends hHclosed hHroot hset_even' w hfiber_U a1 ha1_flow
              ha1_root_u ha1_root_w'
            have hfun :
                (fun d =>
                  @ite (ZMod 2) (d ∈ H)
                    (Classical.decPred (fun e : β' => e ∈ H) d)
                    (1 : ZMod 2) (a1 d)) = aG := by
              funext d
              by_cases hd : d ∈ H <;> simp [aG, hd]
            have haG_flow : IsAFlow G' aG := by
              exact hfun ▸ hpath.1
            have haG_root : incidentEdges G' u' ∩ support aG = ∅ := by
              exact hfun ▸ hpath.2
            obtain ⟨bG, hbG_agree, hbG_flow⟩ :=
              exists_flow_extension G' H b1 hb1_flow
            have hS_supportG : S ⊆ support bG := by
              intro d hd
              have hdGH : d ∈ G'.toGraph.edgeSet \ H := hSsubGH hd
              have hag := hbG_agree d hdGH
              change bG d ≠ 0
              rw [hag]
              exact hS_support hd
            let F : β' → ZMod 2 × ZMod 3 := fun d => (aG d, bG d)
            have hAprod : IsAFlow G' (fun d => (aG d, (0 : ZMod 3))) := by
              unfold IsAFlow at haG_flow ⊢
              intro v
              apply Prod.ext
              · simpa only [Prod.fst_sum] using haG_flow v
              · simp [Prod.snd_sum]
            have hBprod : IsAFlow G' (fun d => ((0 : ZMod 2), bG d)) := by
              unfold IsAFlow at hbG_flow ⊢
              intro v
              apply Prod.ext
              · simp [Prod.fst_sum]
              · simpa only [Prod.snd_sum] using hbG_flow v
            have hFflow : IsAFlow G' F := by
              have hadd := isAFlow_add G' (fun d => (aG d, (0 : ZMod 3)))
                (fun d => ((0 : ZMod 2), bG d)) hAprod hBprod
              simpa [F] using hadd
            have hFnz : IsNowhereZero G' F := by
              unfold IsNowhereZero
              intro hz
              rcases hz with ⟨d, hd, hzero⟩
              by_cases hdH : d ∈ H
              · have hfirst := congrArg Prod.fst hzero
                have hone : (1 : ZMod 2) = 0 := by
                  have hFd : (F d).1 = (1 : ZMod 2) := by
                    simp [F, aG, hdH]
                  rw [hFd] at hfirst
                  exact hfirst
                exact one_ne_zero hone
              · have hdGH : d ∈ G'.toGraph.edgeSet \ H := ⟨hd, hdH⟩
                have hdG1 : d ∈ G1.toGraph.edgeSet :=
                  (contractEdgeSet_edge_mem_iff G' H d).2 ⟨hd, hdH⟩
                by_cases hdS : d ∈ S
                · have hbnonzero : bG d ≠ 0 := by
                    rw [hbG_agree d hdGH]
                    exact hS_support hdS
                  have hsecond := congrArg Prod.snd hzero
                  exact hbnonzero (by simpa [F] using hsecond)
                · have hdG2 : d ∈ G2.toGraph.edgeSet :=
                    (contractEdgeSet_edge_mem_iff G1 S d).2 ⟨hdG1, hdS⟩
                  have haeq : a1 d = a2 d := ha1_agree d ⟨hdG1, hdS⟩
                  have hbeq : bG d = b2 d := by
                    rw [hbG_agree d hdGH, hb1_agree d ⟨hdG1, hdS⟩]
                  have hFeq : F d = F2 d := by
                    apply Prod.ext
                    · simp [F, aG, hdH, haeq, a2]
                    · change bG d = b2 d
                      exact hbeq
                  apply hF2nz
                  exact ⟨d, hdG2, hFeq.symm.trans hzero⟩
            have hFroot :
                incidentEdges G' u' ∩ support (fun d => (F d).1) = ∅ := by
              simpa [F] using haG_root
            exact ⟨F, hFflow, hFnz, hFroot⟩
