import YangEvenCuts.TransportSteinReal
import Mathlib.Analysis.Calculus.MeanValue
namespace YangEvenCuts
open MeasureTheory Filter Set
open scoped Topology Interval
set_option maxHeartbeats 500000
theorem transport_integrate_deriv_bound (F:ℝ→ℂ) (hF:Continuous F) (G:ℝ→ℝ)
    (hG:IntervalIntegrable G volume 0 1) (K:NNReal)
    (hd:∀ t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ F t)
    (hbound:∀ t∈Ioo (0:ℝ) 1,‖deriv F t‖≤G t)
    (hK:∀ t∈Ioo (0:ℝ) 1,G t≤(K:ℝ)):
    ‖F 1-F 0‖≤2*(∫ t in (0:ℝ)..1,G t):=by
  have hLip:LipschitzOnWith K F (Ioo (0:ℝ) 1):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le hd
      (fun t ht=>(hbound t ht).trans (hK t ht)) hy hx
  have hLip':LipschitzOnWith K F (Icc (0:ℝ) 1):=by
    rw [←closure_Ioo (by norm_num : (0:ℝ)≠1)]
    exact hLip.closure hF.continuousOn
  have hR:LipschitzOnWith K (fun t=>(F t).re) (Icc (0:ℝ) 1):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa [dist_eq_norm] using hLip'.dist_le_mul x hx y hy)
  have hI:LipschitzOnWith K (fun t=>(F t).im) (Icc (0:ℝ) 1):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,←Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hLip'.dist_le_mul x hx y hy)
  have hRA:AbsolutelyContinuousOnInterval (fun t=>(F t).re) 0 1:=by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le zero_le_one] using hR
  have hIA:AbsolutelyContinuousOnInterval (fun t=>(F t).im) 0 1:=by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le zero_le_one] using hI
  have hRd (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):deriv (fun x=>(F x).re) t=(deriv F t).re:=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht).hasDerivAt).deriv
  have hId (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):deriv (fun x=>(F x).im) t=(deriv F t).im:=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht).hasDerivAt).deriv
  have hRb: |(F 1).re-(F 0).re|≤∫ t in (0:ℝ)..1,G t:=by
    rw [←hRA.integral_deriv_eq_sub,←Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hRA.intervalIntegrable_deriv.norm hG
    intro t ht
    rw [hRd t ht,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hbound t ht)
  have hIb: |(F 1).im-(F 0).im|≤∫ t in (0:ℝ)..1,G t:=by
    rw [←hIA.integral_deriv_eq_sub,←Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hIA.intervalIntegrable_deriv.norm hG
    intro t ht
    rw [hId t ht,Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hbound t ht)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [Complex.sub_re,Complex.sub_im]; linarith)
end YangEvenCuts
