import YangEvenCuts.TransportGridRayExpectation
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
set_option maxHeartbeats 250000

theorem transport_heat_scaled_symbols (a d g t σ τ corr:ℝ) (hσ:0<σ) (hτ:0<τ)
    (ha:a^2=σ^2) (hd:d^2+g^2=τ^2) (hc:a*d=corr*σ*τ):
    let f:=transportHeatSymbol (a^2) (d^2+g^2) (a*d) t
    f=transportGaussianWeighted (t*σ) (t*τ) corr 0 0 ∧
    (fun p:ℝ×ℝ=>(p.1:ℂ)*f p)=transportGaussianWeighted (t*σ) (t*τ) corr 1 0 ∧
    (fun p:ℝ×ℝ=>(p.2:ℂ)*f p)=transportGaussianWeighted (t*σ) (t*τ) corr 0 1:=by
  dsimp only
  let f:=transportHeatSymbol (a^2) (d^2+g^2) (a*d) t
  have hf:f=transportGaussianWeighted (t*σ) (t*τ) corr 0 0:=by
    funext p
    unfold f transportGaussianWeighted
    simp only [pow_zero,one_mul]
    rw [ha,hd,hc]
    simpa only [Real.sqrt_sq hσ.le,Real.sqrt_sq hτ.le] using transport_heat_gaussian_symbol (σ^2) (τ^2) corr t (sq_nonneg _) (sq_nonneg _) p
  refine ⟨hf,?_,?_⟩
  · change (fun p:ℝ×ℝ=>(p.1:ℂ)*f p)=_
    rw [hf]
    simpa only [pow_one,zero_add] using transportGaussianWeighted_first (t*σ) (t*τ) corr 0 0 1
  · change (fun p:ℝ×ℝ=>(p.2:ℂ)*f p)=_
    rw [hf]
    simpa only [pow_one,zero_add] using transportGaussianWeighted_second (t*σ) (t*τ) corr 0 0 1

theorem transport_heat_variance_scales (a d g σ τ:ℝ) (hσ:0<σ) (hτ:0<τ)
    (ha:a^2=σ^2) (hd:d^2+g^2=τ^2):
    Real.sqrt (transportVariance a d g false:ℝ)=σ ∧ Real.sqrt (transportVariance a d g true:ℝ)=τ:=by
  constructor
  · change Real.sqrt (a^2)=σ
    rw [ha,Real.sqrt_sq hσ.le]
  · change Real.sqrt (d^2+g^2)=τ
    rw [hd,Real.sqrt_sq hτ.le]
end YangEvenCuts
