import YangEvenCuts.TransportComparisonBundleAll
import YangEvenCuts.TransportSelection
import YangEvenCuts.TransportComparisonBundle
import YangEvenCuts.TransportNearMax
import YangEvenCuts.TransportChebSelect
import YangEvenCuts.TransportSelectionAll
import YangEvenCuts.V3TransportComparisonBundleAll
import YangEvenCuts.V3TransportNearMax
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] pairCentralUnit pairCentralProj twoFormLower gradeProject gradeEmbed fullVolume transportVolumeRandom transportRhoMax transportGaussianMeasure maxVolume yang transportY transportWeightedVolume in
theorem v3Transport_selection_eventual_all :
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ),N≤r → r≤s → s≤t →
      let n:=r+s+t
      let R:=particleR n r
      let S:=particleR n s
      let T:=particleR n t
      let K:=transportK r
      let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
      let a:=Real.sqrt R
      let b:=transportCorr r s t*Real.sqrt S
      let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
      ∀ (xIn:HilbertForm (2*n) (2*r)) (yIn:HilbertForm (2*n) (2*s)) (zIn:HilbertForm (2*n) (2*t)),
      ‖xIn‖=1 → ‖yIn‖=1 → ‖zIn‖=1 →
      volume3 (WithLp.ofLp xIn) (WithLp.ofLp yIn) (WithLp.ofLp zIn)=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) →
      ∃ (w:Form (2*n) 2) (X Y Z x₀ y₀ z₀:PlaneFock n) (u:ℝ×ℝ),
        IsUnit w ∧ ‖x₀‖=1 ∧ ‖y₀‖=1 ∧ ‖z₀‖=1 ∧
        gradeProject (2*n) (2*r) x₀=x₀ ∧ gradeProject (2*n) (2*s) y₀=y₀ ∧ gradeProject (2*n) (2*t) z₀=z₀ ∧
        fullVolume x₀ y₀ z₀=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) ∧
        X=pairCentralUnit (twoFormLower w) R eps x₀ ∧ Y=pairCentralUnit (twoFormLower w) S eps y₀ ∧ Z=pairCentralUnit (twoFormLower w) T eps z₀ ∧
        ‖X‖=1 ∧ ‖Y‖=1 ∧ ‖Z‖=1 ∧
        gradeProject (2*n) (2*r) X=X ∧ gradeProject (2*n) (2*s) Y=Y ∧ gradeProject (2*n) (2*t) Z=Z ∧
        pairCentralProj (twoFormLower w) R eps X=X ∧ pairCentralProj (twoFormLower w) S eps Y=Y ∧ pairCentralProj (twoFormLower w) T eps Z=Z ∧
        ‖X-x₀‖≤2*(r:ℝ)^(-(1:ℝ)) ∧ ‖Y-y₀‖≤2*(r:ℝ)^(-(1:ℝ)) ∧ ‖Z-z₀‖≤2*(r:ℝ)^(-(1:ℝ)) ∧
        u∈transportChebWindow R S T ∧
        1-transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))≤‖transportVolumeRandom r s t w X Y Z K u‖ ∧
        1-transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))≤‖transportY w r K u.1 X‖ ∧
        1-transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))≤‖transportY w s K u.2 Y‖ ∧
        1-transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ))≤‖transportY w t K (-u.1-u.2) Z‖ ∧
        x₀=gradeEmbed (WithLp.ofLp xIn) ∧ y₀=gradeEmbed (WithLp.ofLp yIn) ∧ z₀=gradeEmbed (WithLp.ofLp zIn):=by
  obtain ⟨N,hN,hbundle⟩:=v3Transport_comparison_bundle_eventual_all
  obtain ⟨M,hM,hnearmax⟩:=v3Transport_nearmax_eventual
  refine ⟨N+M+1,by omega,?_⟩
  intro r s t hr hrs hst
  dsimp only
  intro xIn yIn zIn hxIn hyIn hzIn hvolIn
  let n:=r+s+t
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let K:=transportK r
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let a:=Real.sqrt R
  let b:=transportCorr r s t*Real.sqrt S
  let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
  have hr0:0<r:=by omega
  have hs0:0<s:=by omega
  have ht0:0<t:=by omega
  have hK:0≤K:=by unfold K transportK; positivity
  obtain ⟨w,X,Y,Z,x₀,y₀,z₀,hw,hx,hy,hz,hgx,hgy,hgz,hvol,hXeq,hYeq,hZeq,hX,hY,hZ,hgX,hgY,hgZ,
    hpX,hpY,hpZ,herrX,herrY,herrZ,hdiff,hxeq,hyeq,hzeq⟩:=hbundle r s t (by omega) hrs hst hK xIn yIn zIn hxIn hyIn hzIn hvolIn
  let F:=transportVolumeRandom r s t w X Y Z K
  let E:=∫ u,F u ∂transportGaussianMeasure a b c
  let ε:=2*transportComparisonConstant*(r:ℝ)^(-(1/4000:ℝ))
  have hCpos:0<transportComparisonConstant:=by unfold transportComparisonConstant; positivity [transportPhysicalConstant_pos]
  have hε:0<ε:=by unfold ε; positivity
  have hmax:=hnearmax r s t (by omega) hrs hst hK
  have hdiff':‖E-(transportRho r s t:ℂ)‖≤ε:=by
    apply hdiff.trans
    unfold ε
    calc
      _≤transportComparisonConstant*(r:ℝ)^(-(1/4000:ℝ))*2:=mul_le_mul_of_nonneg_left hmax (by positivity)
      _=_:=by ring
  have hreal:=Complex.re_le_norm ((transportRho r s t:ℂ)-E)
  rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at hreal
  have hmean:1-ε≤E.re:=by linarith only [hreal,hdiff',transportRho_one_le r s t]
  have hF:=transport_volume_random_integrable r s t hr0 hs0 ht0 w X Y Z K a b c hgX hgY hgZ
  have hFn (p:ℝ×ℝ):‖F p‖≤1:=transport_volume_random_norm r s t hr0 hs0 ht0 w X Y Z K p hgX hgY hgZ hX.le hY.le hZ.le
  obtain ⟨ha,hb,hc,hR,hS,hT⟩:=transport_covariance_three r s t hr0 hrs hst
  obtain ⟨u,hu,hure⟩:=transportCheb_select a b c R S T hR hS hT ha hb hc F hF hFn ε hε hmean
  have hlo:1-2*ε≤‖F u‖:=hure.trans (Complex.re_le_norm _)
  let x:=transportY w r K u.1 X
  let y:=transportY w s K u.2 Y
  let z:=transportY w t K (-u.1-u.2) Z
  have hnx:‖x‖≤1:=transportY_norm w r (by omega) K u.1 X hgX hX.le
  have hny:‖y‖≤1:=transportY_norm w s (by omega) K u.2 Y hgY hY.le
  have hnz:‖z‖≤1:=transportY_norm w t (by omega) K (-u.1-u.2) Z hgZ hZ.le
  have hprod:‖F u‖≤‖x‖*‖y‖*‖z‖:=by
    unfold F transportVolumeRandom
    exact transport_weighted_volume_bound r s t hr0 hs0 ht0 _ _ _
      (transportY_even w r K u.1 X hgX) (transportY_even w s K u.2 Y hgY) (transportY_even w t K (-u.1-u.2) Z hgZ)
  have hprodlo:=hlo.trans hprod
  have hxlo:1-2*ε≤‖x‖:=hprodlo.trans (by
    calc
      _≤‖x‖*1*1:=by gcongr
      _=_:=by ring)
  have hylo:1-2*ε≤‖y‖:=hprodlo.trans (by
    calc
      _≤1*‖y‖*1:=by gcongr
      _=_:=by ring)
  have hzlo:1-2*ε≤‖z‖:=hprodlo.trans (by
    calc
      _≤1*1*‖z‖:=by gcongr
      _=_:=by ring)
  have hεeq:2*ε=transportSelectConstant*(r:ℝ)^(-(1/4000:ℝ)):=by unfold ε transportSelectConstant; ring
  rw [hεeq] at hlo hxlo hylo hzlo
  exact ⟨w,X,Y,Z,x₀,y₀,z₀,u,hw,hx,hy,hz,hgx,hgy,hgz,hvol,hXeq,hYeq,hZeq,hX,hY,hZ,hgX,hgY,hgZ,hpX,hpY,hpZ,
    herrX,herrY,herrZ,hu,hlo,hxlo,hylo,hzlo,hxeq,hyeq,hzeq⟩
end YangEvenCuts
