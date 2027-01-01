import YangEvenCuts.PairModeCommon
import YangEvenCuts.PairModeSigma
import YangEvenCuts.PairModeEndpoint
import YangEvenCuts.V3PairModeRecovery
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem v3PairMode_common_eventual  :
    ∃ R:ℕ, 1 ≤ R ∧ ∀ (r s t:ℕ), R ≤ r → r ≤ s → s ≤ t →
      ∀ (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t)),
      ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ) →
      ∃ w:Form (2*(r+s+t)) 2, IsUnit w ∧ ∀ j:Fin 3,
      1-(4*pairModeErrC+704*concentrationConstant)*(r:ℝ)^(-(1/1100:ℝ)) ≤
        ‖normalizedLower (physicalSlotR (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t) j)
          w (physicalSlot x y z j)‖^2 := by
  obtain ⟨R,hR,hmode⟩:=v3PairMode_middle_eventual
  refine ⟨R,hR,?_⟩
  intro r s t hr hrs hst x y z hx hy hz he
  have hr0:0 < r:=by omega
  obtain ⟨w,hw,hm⟩:=hmode r s t hr hrs hst x y z hx hy hz he
  refine ⟨w,hw,?_⟩
  intro j
  have he':(volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)).re=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):=by
    simpa using congrArg Complex.re he
  have hE:0 ≤ 2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ)):=by unfold pairModeErrC; positivity
  have hh:=pairMode_common_bound hr0 hrs hst x y z hx hy hz he' w hw _ hE hm j
  have hσ:=pairMode_sigma_rate r s t hr0 hrs hst
  have hc:=concentrationConstant_pos
  have hσ':32*concentrationConstant*concentrationSigma r (transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
    (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t))≤
    32*concentrationConstant*(11*(r:ℝ)^(-(1/1100:ℝ))):=mul_le_mul_of_nonneg_left hσ (by positivity)
  have hstep:1-(4*pairModeErrC+704*concentrationConstant)*(r:ℝ)^(-(1/1100:ℝ))≤
      1-2*(2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ))+32*concentrationConstant*concentrationSigma r (transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t))):=by linarith only [hσ']
  exact hstep.trans hh
end YangEvenCuts
