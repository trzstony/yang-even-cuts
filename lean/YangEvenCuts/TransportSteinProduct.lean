import YangEvenCuts.TransportSteinComplex
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 500000
noncomputable def transportNormalProd : Measure (ℝ × ℝ):=(gaussianReal 0 1).prod (gaussianReal 0 1)
instance : IsProbabilityMeasure transportNormalProd := by unfold transportNormalProd; infer_instance

theorem transportNormalProd_ae_diff (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F):
    ∀ᵐ p ∂transportNormalProd,DifferentiableAt ℝ F p:=by
  have ha:=gaussianReal_absolutelyContinuous 0 (by norm_num : (1:NNReal)≠0)
  exact (ha.prod ha).ae_le (hF.ae_differentiableAt (μ:=volume))

theorem transport_fderiv_first (F:ℝ×ℝ→ℂ) (p:ℝ×ℝ) (h:DifferentiableAt ℝ F p):
    deriv (fun x=>F (x,p.2)) p.1=fderiv ℝ F p (1,0):=by
  exact (h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

theorem transport_fderiv_second (F:ℝ×ℝ→ℂ) (p:ℝ×ℝ) (h:DifferentiableAt ℝ F p):
    deriv (fun x=>F (p.1,x)) p.2=fderiv ℝ F p (0,1):=by
  exact (h.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

theorem transport_lipschitz_first (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F) (y:ℝ):
    LipschitzWith K (fun x=>F (x,y)):=by
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  simpa [Prod.dist_eq] using hF.dist_le_mul (x,y) (x',y)

theorem transport_lipschitz_second (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F) (x:ℝ):
    LipschitzWith K (fun y=>F (x,y)):=by
  apply LipschitzWith.of_dist_le_mul
  intro y y'
  simpa [Prod.dist_eq] using hF.dist_le_mul (x,y) (x,y')

theorem transport_stein_product_first (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hA:0≤A) (hb:∀ p,‖F p‖≤A):
    (∫ p,p.1 • F p ∂transportNormalProd)=(∫ p,fderiv ℝ F p (1,0) ∂transportNormalProd):=by
  have hX:Integrable (fun p:ℝ×ℝ=>p.1 • F p) transportNormalProd:=by
    apply ((transport_standard_gaussian_id_integrable.comp_fst (gaussianReal 0 1)).norm.const_mul A).mono'
    · exact (continuous_fst.smul hF.continuous).aestronglyMeasurable
    · filter_upwards with p
      rw [norm_smul,mul_comm A]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hD:Integrable (fun p:ℝ×ℝ=>deriv (fun x=>F (x,p.2)) p.1) transportNormalProd:=by
    refine Integrable.of_bound (f:=fun p:ℝ×ℝ=>deriv (fun x=>F (x,p.2)) p.1) ?_ (K:ℝ) ?_
    · have hm:=measurable_deriv_with_param (f:=fun y x:ℝ=>F (x,y))
        (by change Continuous (fun p:ℝ×ℝ=>F (p.2,p.1)); exact hF.continuous.comp (continuous_snd.prodMk continuous_fst))
      exact (hm.comp (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
    · exact Eventually.of_forall (fun p=>norm_deriv_le_of_lipschitz (transport_lipschitz_first F K hF p.2))
  have he:(fun p:ℝ×ℝ=>deriv (fun x=>F (x,p.2)) p.1)=ᵐ[transportNormalProd]
      (fun p=>fderiv ℝ F p (1,0)):=by
    filter_upwards [transportNormalProd_ae_diff F K hF] with p hp
    exact transport_fderiv_first F p hp
  rw [←integral_congr_ae he]
  unfold transportNormalProd at *
  rw [integral_prod_symm _ hX,integral_prod_symm _ hD]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Complex.real_smul]
  exact transport_stein_complex (fun x=>F (x,y)) K (transport_lipschitz_first F K hF y) A hA (fun x=>hb (x,y))

theorem transport_stein_product_second (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hA:0≤A) (hb:∀ p,‖F p‖≤A):
    (∫ p,p.2 • F p ∂transportNormalProd)=(∫ p,fderiv ℝ F p (0,1) ∂transportNormalProd):=by
  have hX:Integrable (fun p:ℝ×ℝ=>p.2 • F p) transportNormalProd:=by
    apply ((transport_standard_gaussian_id_integrable.comp_snd (gaussianReal 0 1)).norm.const_mul A).mono'
    · exact (continuous_snd.smul hF.continuous).aestronglyMeasurable
    · filter_upwards with p
      rw [norm_smul,mul_comm A]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hD:Integrable (fun p:ℝ×ℝ=>deriv (fun x=>F (p.1,x)) p.2) transportNormalProd:=by
    refine Integrable.of_bound (f:=fun p:ℝ×ℝ=>deriv (fun x=>F (p.1,x)) p.2) ?_ (K:ℝ) ?_
    · exact (measurable_deriv_with_param (f:=fun y x:ℝ=>F (y,x)) hF.continuous).aestronglyMeasurable
    · exact Eventually.of_forall (fun p=>norm_deriv_le_of_lipschitz (transport_lipschitz_second F K hF p.1))
  have he:(fun p:ℝ×ℝ=>deriv (fun x=>F (p.1,x)) p.2)=ᵐ[transportNormalProd]
      (fun p=>fderiv ℝ F p (0,1)):=by
    filter_upwards [transportNormalProd_ae_diff F K hF] with p hp
    exact transport_fderiv_second F p hp
  rw [←integral_congr_ae he]
  unfold transportNormalProd at *
  rw [integral_prod _ hX,integral_prod _ hD]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Complex.real_smul]
  exact transport_stein_complex (fun y=>F (x,y)) K (transport_lipschitz_second F K hF x) A hA (fun y=>hb (x,y))
end YangEvenCuts
