import YangEvenCuts.TransportSteinGaussian
import Mathlib.Analysis.Calculus.Rademacher
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter

theorem transport_standard_gaussian_id_integrable :
    Integrable (fun x:ℝ=>x) (gaussianReal 0 1):=by
  exact integrable_of_mem_interior_integrableExpSet (by simp [integrableExpSet_fun_id_gaussianReal])

theorem transport_stein_complex (f:ℝ→ℂ) (K:NNReal) (hf:LipschitzWith K f)
    (A:ℝ) (hA:0≤A) (hb:∀ x,‖f x‖≤A):
    (∫ x:ℝ,(x:ℂ)*f x ∂gaussianReal 0 1)=(∫ x:ℝ,deriv f x ∂gaussianReal 0 1):=by
  let γ:=gaussianReal 0 1
  have hX:Integrable (fun x:ℝ=>(x:ℂ)*f x) γ:=by
    apply (transport_standard_gaussian_id_integrable.norm.const_mul A).mono'
    · exact (Complex.continuous_ofReal.mul hf.continuous).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,Complex.norm_real,mul_comm A]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have hD:Integrable (deriv f) γ:=
    Integrable.of_bound (measurable_deriv f).aestronglyMeasurable K
      (Eventually.of_forall (fun _=>norm_deriv_le_of_lipschitz hf))
  have hae:∀ᵐ x ∂γ,DifferentiableAt ℝ f x:=
    (gaussianReal_absolutelyContinuous 0 (by norm_num : (1:NNReal)≠0)).ae_le
      (hf.ae_differentiableAt (μ:=volume))
  have hRe:LipschitzWith K (fun x=>(f x).re):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa [dist_eq_norm] using hf.dist_le_mul x y)
  have hIm:LipschitzWith K (fun x=>(f x).im):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,←Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hf.dist_le_mul x y)
  have hReD:(fun x=>deriv (fun t=>(f t).re) x)=ᵐ[γ](fun x=>(deriv f x).re):=by
    filter_upwards [hae] with x hx
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv
  have hImD:(fun x=>deriv (fun t=>(f t).im) x)=ᵐ[γ](fun x=>(deriv f x).im):=by
    filter_upwards [hae] with x hx
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv
  have hR:=transport_standard_gaussian_stein (fun x=>(f x).re) K hRe A hA
    (fun x=>(Complex.abs_re_le_norm _).trans (hb x))
  have hI:=transport_standard_gaussian_stein (fun x=>(f x).im) K hIm A hA
    (fun x=>(Complex.abs_im_le_norm _).trans (hb x))
  apply Complex.ext
  · rw [←Complex.reCLM_apply,←Complex.reCLM.integral_comp_comm hX,
      ←Complex.reCLM_apply,←Complex.reCLM.integral_comp_comm hD]
    simp only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact hR.trans (integral_congr_ae hReD)
  · rw [←Complex.imCLM_apply,←Complex.imCLM.integral_comp_comm hX,
      ←Complex.imCLM_apply,←Complex.imCLM.integral_comp_comm hD]
    simp only [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact hI.trans (integral_congr_ae hImD)
end YangEvenCuts
