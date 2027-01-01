import YangEvenCuts.TransportSelectionAll
import YangEvenCuts.SubsetCentralReturn
import YangEvenCuts.SubsetReturnCompare
import YangEvenCuts.SubsetReturnCutoff
import YangEvenCuts.InverseTransportBridge
import YangEvenCuts.SubsetGradeReturnAll
import YangEvenCuts.V3TransportSelectionAll
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] gradeProject gradeEmbed twoFormLower pairCentralProj pairCentralUnit transportY fullVolume maxVolume transportVolumeRandom inverseExteriorExponential
theorem v3Subset_grade_return_eventual_all (η:ℝ) (hη:0<η):
    ∃ N:ℕ,1≤N ∧ ∀ r s t:ℕ,N≤r → r≤s → s≤t →
      let n:=r+s+t
      ∀ (xIn:HilbertForm (2*n) (2*r)) (yIn:HilbertForm (2*n) (2*s)) (zIn:HilbertForm (2*n) (2*t)),
      ‖xIn‖=1 → ‖yIn‖=1 → ‖zIn‖=1 →
      volume3 (WithLp.ofLp xIn) (WithLp.ofLp yIn) (WithLp.ofLp zIn)=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) →
      ∃ (x y z:PlaneFock n) (e:Frame (2*n)) (twt:Fin n→ℝ) (v:Form (2*n) 2) (ξ:ℂ),
        ‖x‖=1 ∧ ‖y‖=1 ∧ ‖z‖=1 ∧
        gradeProject (2*n) (2*r) x=x ∧ gradeProject (2*n) (2*s) y=y ∧ gradeProject (2*n) (2*t) z=z ∧
        fullVolume x y z=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) ∧
        (∀ i,0≤twt i) ∧ (∑ i,twt i)=1 ∧ IsUnit v ∧
        v=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (twt i))) ∧
        (r:ℝ)*(s:ℝ)*subsetDeviation Finset.univ (1/(n:ℝ)) twt≤η ∧
        ‖ξ‖=1 ∧ ‖x-ξ • gradeEmbed (Q v r)‖≤η ∧
        x=gradeEmbed (WithLp.ofLp xIn) ∧ y=gradeEmbed (WithLp.ofLp yIn) ∧ z=gradeEmbed (WithLp.ofLp zIn):=by
  obtain ⟨h,hh,hh1,hhκ,hhRate,hhAlign,hhReturn⟩:=subsetMajor_cutoff (η/2) (by positivity)
  let κ:=min h (η/2)
  have hκ:0<κ:=lt_min hh (by positivity)
  have hκh:κ≤h:=min_le_left _ _
  have hκη:κ≤η:=by have H:min h (η/2)≤η/2:=min_le_right _ _; linarith
  obtain ⟨N,hN,Hsel⟩:=v3Transport_selection_eventual_all
  obtain ⟨M,hM,Hexp⟩:=transport_first_exponential_eventual κ hκ
  obtain ⟨J,hJ,Hinv⟩:=subset_inv_sqrt_cutoff h hh
  obtain ⟨A,hA,Hpow⟩:=subset_small_power_cutoff (1/1200) 1 (min h (1/2)) (by norm_num) (by norm_num) (lt_min hh (by norm_num))
  have hc:0≤transportSelectConstant:=by unfold transportSelectConstant transportComparisonConstant; positivity [transportPhysicalConstant_pos]
  obtain ⟨B,hB,Hnear⟩:=subset_small_power_cutoff (1/4000) (2*transportSelectConstant) h (by norm_num) (by positivity) hh
  obtain ⟨L,hL,Hclose⟩:=subset_small_power_cutoff 1 2 (η/2) (by norm_num) (by norm_num) (by positivity)
  let P:=⌈Real.exp 1⌉₊
  refine ⟨N+M+J+A+B+L+P+100,by omega,?_⟩
  intro r s t hr hrs hst
  dsimp only
  intro xIn yIn zIn hxIn hyIn hzIn hvolIn
  let n:=r+s+t
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let K:=transportK r
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let ε:=transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))
  have hn:3*r≤n:=by unfold n; omega
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hR:0<R:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  have hK:1≤K:=by
    have HH:Real.exp 1≤(r:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show P≤r by omega))
    exact (by norm_num : (1:ℝ)≤20).trans (transportK_lower r HH)
  obtain ⟨w,X,Y,Z,x,y,z,u,hw,hx,hy,hz,hgx,hgy,hgz,hvol,hXeq,hYeq,hZeq,hX,hY,hZ,hgX,hgY,hgZ,hpX,hpY,hpZ,herrX,herrY,herrZ,hu,hvolnear,hYnear,hYnear2,hYnear3,hxeq,hyeq,hzeq⟩:=
    Hsel r s t (by omega) hrs hst xIn yIn zIn hxIn hyIn hzIn hvolIn
  obtain ⟨e,twt,v,Tval,ζ,htwt,hsumt,hv,hvframe,hQ,hQlo,hQhi,hζ,hdiff,hclose⟩:=
    Hexp r s t (by omega) hrs hst w X Y Z u hX.le hY.le hZ.le hgX hgY hgZ hYnear hYnear2 hYnear3 hvolnear
  have hvframe':v=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (twt i))):=by rw [inverseFramePairForm]; exact hvframe
  rw [hvframe'] at hclose
  have hdiff':(r:ℝ)*(s:ℝ)*subsetDeviation Finset.univ (1/(n:ℝ)) twt≤κ:=hdiff
  have hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) twt≤κ:=by
    have hD:0≤subsetDeviation Finset.univ (1/(n:ℝ)) twt:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have H:(r:ℝ)≤s:=by exact_mod_cast hrs
    have HH:=mul_le_mul_of_nonneg_right H (show 0≤(r:ℝ)*subsetDeviation Finset.univ (1/(n:ℝ)) twt by positivity)
    nlinarith only [HH,hdiff']
  have hinv:1/Real.sqrt (r:ℝ)≤h:=Hinv r (by omega)
  have heps:0≤eps:=by unfold eps; positivity
  have hepsh:eps≤h:=by
    have H:=Hpow r (by omega); rw [one_mul] at H
    exact H.trans (min_le_left _ _)
  have heps1:eps≤1/2:=by
    have H:=Hpow r (by omega); rw [one_mul] at H
    exact H.trans (min_le_right _ _)
  have hε:0≤ε:=by unfold ε; positivity
  have hεh:2*ε≤h:=by
    have H:=Hnear r (by omega)
    unfold ε
    nlinarith only [H]
  have hYnorm:‖transportY w r K u.1 X‖≤1:=transportY_norm w r (by omega) K u.1 X hgX hX.le
  have hnorm:1-‖transportY w r K u.1 X‖^2≤2*ε:=by
    change 1-ε≤‖transportY w r K u.1 X‖ at hYnear
    nlinarith only [hYnear,sq_nonneg (1-‖transportY w r K u.1 X‖)]
  have hu':|u.1|≤4*Real.sqrt (r:ℝ):=by
    have H:|u.1|≤4*Real.sqrt R:=hu.1
    exact H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (subsetCentral_R n r (by omega) hn).2) (by norm_num))
  obtain ⟨hRate,hSelect,hAlign,hRet⟩:=subsetReturn_major_compare n r (by omega) hn h κ eps (2*ε) κ hh.le hκ.le heps (by positivity) hκ.le hκh hepsh hεh hκh hinv
  have hκ2:8*Real.exp 2*κ≤1/2:=(mul_le_mul_of_nonneg_left hκh (by positivity)).trans hhκ
  obtain ⟨ξ,hξ,hReturn⟩:=subsetCentral_return e twt htwt hsumt r (by omega) hn κ hκ.le (hκh.trans hh1) hκ2 hd (hRate.trans hhRate)
    w hw X hgX hX.le K u.1 Tval eps hK hu' hQ.le heps heps1 hpX ζ hζ (2*ε) κ (by positivity) hκ.le hnorm hclose
    (subsetAlignMajor h) (subsetMajor_positive h hh.le).2.2.1 hhAlign hAlign
  have hReturn':‖X-ξ • gradeEmbed (Q v r)‖≤η/2:=by
    rw [hvframe']
    exact hReturn.trans (hRet.trans hhReturn)
  have hXclose:‖X-x‖≤η/2:=herrX.trans (Hclose r (by omega))
  refine ⟨x,y,z,e,twt,v,ξ,hx,hy,hz,hgx,hgy,hgz,hvol,htwt,hsumt,hv,hvframe',hdiff'.trans hκη,hξ,?_,hxeq,hyeq,hzeq⟩
  have H:=norm_add_le (x-X) (X-ξ • gradeEmbed (Q v r))
  rw [sub_add_sub_cancel,norm_sub_rev x X] at H
  linarith only [H,hXclose,hReturn']

end YangEvenCuts
