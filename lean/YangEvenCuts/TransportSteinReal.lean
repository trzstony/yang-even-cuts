import YangEvenCuts.TransportGaussianCharacter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
namespace YangEvenCuts
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

noncomputable def transportNormalKernel (x:ℝ):ℝ:=Real.exp (-(x^2)/2)

theorem transportNormalKernel_deriv (x:ℝ):
    HasDerivAt transportNormalKernel (-x*transportNormalKernel x) x:=by
  unfold transportNormalKernel
  have h:HasDerivAt (fun x:ℝ=>-(x^2)/2) (-x) x:=by
    convert (((hasDerivAt_id x).pow 2).neg).div_const 2 using 1 <;> norm_num [id] <;> ring
  convert h.exp using 1 <;> ring

theorem transportNormalKernel_integrable:Integrable transportNormalKernel volume:=by
  unfold transportNormalKernel
  convert integrable_exp_neg_mul_sq (b:=1/2) (by norm_num) using 1
  funext x
  congr 1
  ring

theorem transportNormalKernel_x_integrable:Integrable (fun x:ℝ=>x*transportNormalKernel x) volume:=by
  unfold transportNormalKernel
  convert integrable_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) using 1
  funext x
  congr 2
  ring

set_option maxHeartbeats 300000 in
theorem transportNormalKernel_tendsto:Tendsto transportNormalKernel atTop (𝓝 0):=by
  have h₀:Tendsto (fun x:ℝ=>x^2) atTop atTop:=tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)
  have h:Tendsto (fun x:ℝ=>x^2/2) atTop atTop:=Filter.Tendsto.atTop_div_const (r:=(2:ℝ)) (by norm_num) h₀
  unfold transportNormalKernel
  have hh:=Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  refine hh.congr (fun x=>?_)
  simp only [Function.comp_apply]
  congr 1
  ring

theorem transportNormalKernel_even (x:ℝ):transportNormalKernel (-x)=transportNormalKernel x:=by
  unfold transportNormalKernel
  rw [neg_sq]

theorem transport_normal_stein_real (f:ℝ→ℝ) (K:NNReal) (hf:LipschitzWith K f) (A:ℝ) (hA:0≤A)
    (hb:∀ x,|f x|≤A):
    (∫ x:ℝ,x*transportNormalKernel x*f x)=(∫ x:ℝ,transportNormalKernel x*deriv f x):=by
  let p:=transportNormalKernel
  have hp:∀ x,0≤p x:=fun _=>Real.exp_nonneg _
  have hif:Integrable (fun x:ℝ=>x*p x*f x) volume:=by
    apply (transportNormalKernel_x_integrable.norm.const_mul A).mono' (by
      unfold p transportNormalKernel
      exact ((by fun_prop : Continuous (fun x:ℝ=>x*Real.exp (-(x^2)/2))).mul hf.continuous).aestronglyMeasurable)
    filter_upwards with x
    rw [norm_mul,mul_comm A]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have hid:Integrable (fun x:ℝ=>p x*deriv f x) volume:=by
    apply (transportNormalKernel_integrable.norm.const_mul (K:ℝ)).mono'
    · exact ((by unfold p transportNormalKernel; fun_prop : Measurable p).mul (measurable_deriv f)).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,mul_comm (K:ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hf) (norm_nonneg _)
  have H (u:ℝ): (∫ x in -u..u,p x*deriv f x)-(∫ x in -u..u,x*p x*f x)=f u*p u-f (-u)*p (-u):=by
    have hacf:AbsolutelyContinuousOnInterval f (-u) u:=hf.lipschitzOnWith.absolutelyContinuousOnInterval
    have hacp:AbsolutelyContinuousOnInterval p (-u) u:=(show ContDiff ℝ 1 p by unfold p transportNormalKernel; fun_prop).contDiffOn.absolutelyContinuousOnInterval
    have he:=hacf.integral_deriv_mul_eq_sub hacp
    have heq:∀ x,deriv p x= -x*p x:=fun x=>(transportNormalKernel_deriv x).deriv
    simp_rw [heq] at he
    have heq' (x:ℝ):deriv f x*p x+f x*(-x*p x)=p x*deriv f x-x*p x*f x:=by ring
    simp_rw [heq'] at he
    rw [intervalIntegral.integral_sub hid.intervalIntegrable hif.intervalIntegrable] at he
    exact he
  have hlim₁:=intervalIntegral_tendsto_integral hid (a:=fun u:ℝ=>-u) (b:=id) tendsto_neg_atTop_atBot tendsto_id
  have hlim₂:=intervalIntegral_tendsto_integral hif (a:=fun u:ℝ=>-u) (b:=id) tendsto_neg_atTop_atBot tendsto_id
  have hlim: Tendsto (fun u:ℝ=>f u*p u-f (-u)*p (-u)) atTop (𝓝 0):=by
    have htop:Tendsto (fun u:ℝ=>‖f u*p u‖) atTop (𝓝 0):=by
      apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using transportNormalKernel_tendsto.const_mul A)
      intro u
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hp u)]
      exact mul_le_mul_of_nonneg_right (hb u) (hp u)
    have hbot:Tendsto (fun u:ℝ=>‖f (-u)*p (-u)‖) atTop (𝓝 0):=by
      apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using transportNormalKernel_tendsto.const_mul A)
      intro u
      rw [show p (-u)=p u from transportNormalKernel_even u,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hp u)]
      exact mul_le_mul_of_nonneg_right (hb (-u)) (hp u)
    have htop':Tendsto (fun u:ℝ=>f u*p u) atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr htop
    have hbot':Tendsto (fun u:ℝ=>f (-u)*p (-u)) atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr hbot
    simpa using htop'.sub hbot'
  have hl:=hlim₁.sub hlim₂
  have he:Tendsto (fun u:ℝ=> (∫ x in -u..u,p x*deriv f x)-(∫ x in -u..u,x*p x*f x)) atTop (𝓝 0):=
    hlim.congr' (Eventually.of_forall (fun u=>(H u).symm))
  exact (sub_eq_zero.mp (tendsto_nhds_unique hl he)).symm
end YangEvenCuts
