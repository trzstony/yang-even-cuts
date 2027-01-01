import YangEvenCuts.TransportSteinReal
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory

theorem transport_standard_gaussian_stein (f:ℝ→ℝ) (K:NNReal) (hf:LipschitzWith K f)
    (A:ℝ) (hA:0≤A) (hb:∀ x,|f x|≤A):
    (∫ x:ℝ,x*f x ∂gaussianReal 0 1)=(∫ x:ℝ,deriv f x ∂gaussianReal 0 1):=by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)]
  have hp (x:ℝ):gaussianPDFReal 0 1 x=(Real.sqrt (2*Real.pi))⁻¹*transportNormalKernel x:=by
    unfold gaussianPDFReal transportNormalKernel
    simp
  simp_rw [hp,smul_eq_mul,mul_assoc]
  rw [integral_const_mul,integral_const_mul]
  congr 1
  have he:(fun x:ℝ=>transportNormalKernel x*(x*f x))=(fun x:ℝ=>x*transportNormalKernel x*f x):=by funext x; ring
  rw [he]
  exact transport_normal_stein_real f K hf A hA hb
end YangEvenCuts
