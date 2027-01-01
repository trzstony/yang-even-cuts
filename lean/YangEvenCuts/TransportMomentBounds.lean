import YangEvenCuts.TransportGaussianMarginals
import YangEvenCuts.TransportRayError
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
set_option maxHeartbeats 500000

theorem transport_gaussian_sq_integrable (V:NNReal):
    Integrable (fun x:ℝ=>x^2) (gaussianReal 0 V):=
  integrable_pow_of_mem_interior_integrableExpSet (by simp [integrableExpSet_fun_id_gaussianReal]) 2

theorem transport_gaussian_sq_integral (V:NNReal):
    (∫ x:ℝ,x^2 ∂gaussianReal 0 V)=(V:ℝ):=by
  have h:=variance_fun_id_gaussianReal (μ:=0) (v:=V)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

noncomputable def transportCoord (a b c:ℝ) (k:Bool) (p:ℝ×ℝ):ℝ:=
  if k then (transportTriangular a b c p).2 else (transportTriangular a b c p).1

noncomputable def transportVariance (a b c:ℝ) (k:Bool):NNReal:=
  if k then ⟨b^2+c^2,by positivity⟩ else ⟨a^2,sq_nonneg _⟩

theorem transportCoord_continuous (a b c:ℝ) (k:Bool):Continuous (transportCoord a b c k):=by
  cases k <;> unfold transportCoord <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem transportCoord_map (a b c:ℝ) (k:Bool):
    transportNormalProd.map (transportCoord a b c k)=gaussianReal 0 (transportVariance a b c k):=by
  cases k
  · exact transportGaussian_marginal_first a b c
  · exact transportGaussian_marginal_second a b c

theorem transportCoord_integrable (a b c:ℝ) (k:Bool):
    Integrable (transportCoord a b c k) transportNormalProd:=
  transport_ray_coord_integrable a b c k

theorem transportCoord_sq_integrable (a b c:ℝ) (k:Bool):
    Integrable (fun p=>(transportCoord a b c k p)^2) transportNormalProd:=by
  have h:=transport_gaussian_sq_integrable (transportVariance a b c k)
  rw [←transportCoord_map] at h
  exact (integrable_map_measure (by fun_prop) (transportCoord_continuous a b c k).measurable.aemeasurable).mp h

theorem transportCoord_sq_integral (a b c:ℝ) (k:Bool):
    (∫ p,(transportCoord a b c k p)^2 ∂transportNormalProd)=(transportVariance a b c k:ℝ):=by
  rw [←transport_gaussian_sq_integral (transportVariance a b c k),←transportCoord_map,
    integral_map (transportCoord_continuous a b c k).measurable.aemeasurable (by fun_prop)]

section
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
variable [IsProbabilityMeasure μ]

theorem transport_abs_first_moment (X:Ω→ℝ) (hX:Integrable X μ)
    (hX2:Integrable (fun p=>X p^2) μ) (σ:ℝ) (hσ:0<σ)
    (hv:(∫ p,X p^2 ∂μ)=σ^2):
    (∫ p,|X p| ∂μ)≤σ:=by
  have hI:Integrable (fun p=>|X p|) μ:=hX.abs
  have hA:Integrable (fun p=>2*σ*|X p|) μ:=hI.const_mul _
  have hB:Integrable (fun p=>X p^2+σ^2) μ:=hX2.add (integrable_const _)
  have hh:=integral_mono hA hB (fun p=>by
    nlinarith [sq_nonneg (|X p|-σ),sq_abs (X p)])
  rw [integral_const_mul,integral_add hX2 (integrable_const _),integral_const,hv] at hh
  simp [measureReal_def] at hh
  nlinarith only [hh,mul_pos hσ (show 0<2 by norm_num : (0:ℝ)<2)]

theorem transport_abs_restricted_moment (X:Ω→ℝ) (hX:Integrable X μ)
    (hX2:Integrable (fun p=>X p^2) μ) (σ δ:ℝ) (hσ:0<σ) (hδ:0<δ)
    (hv:(∫ p,X p^2 ∂μ)=σ^2) (s:Set Ω) (hs:MeasurableSet s)
    (hp:μ.real s≤δ^2):
    (∫ p in s,|X p| ∂μ)≤σ*δ:=by
  have hA:Integrable (fun p=>2*σ*δ*|X p|) (μ.restrict s):=(hX.abs.const_mul _).restrict
  have hB:Integrable (fun p=>δ^2*X p^2+σ^2) (μ.restrict s):=((hX2.const_mul _).add (integrable_const _)).restrict
  have hh:=integral_mono hA hB (fun p=>by
    nlinarith [sq_nonneg (δ*|X p|-σ),congrArg (fun x:ℝ=>δ^2*x) (sq_abs (X p))])
  have hsub:(∫ p in s,X p^2 ∂μ)≤σ^2:=by
    rw [←hv]
    exact setIntegral_le_integral hX2 (Eventually.of_forall (fun _=>sq_nonneg _))
  rw [integral_const_mul,integral_add (hX2.const_mul _).restrict (integrable_const _),integral_const_mul,integral_const,
    measureReal_restrict_apply_univ] at hh
  simp only [smul_eq_mul] at hh
  have hC:=mul_le_mul_of_nonneg_left hsub (sq_nonneg δ)
  have hD:=mul_le_mul_of_nonneg_right hp (sq_nonneg σ)
  have hh' : 2*σ*δ*(∫ p in s,|X p| ∂μ)≤2*(σ*δ)*(σ*δ):=by nlinarith only [hh,hC,hD]
  nlinarith only [hh', mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) hσ) hδ]
end
end YangEvenCuts
