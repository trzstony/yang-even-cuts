import YangEvenCuts.TransportScaledStein
import YangEvenCuts.TransportGaussianDerivative
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 500000
noncomputable def transportRayError (F:ℝ×ℝ→ℂ) (v X:ℝ×ℝ) (z:ℝ) (k:Bool):ℂ:=
  if k then fderiv ℝ F (z • X) (0,1)+v.2 • F (z • X)
  else fderiv ℝ F (z • X) (1,0)+v.1 • F (z • X)

theorem transport_ray_coord_integrable (a b c:ℝ) (k:Bool):
    Integrable (fun p=>if k then (transportTriangular a b c p).2 else (transportTriangular a b c p).1)
      transportNormalProd:=by
  cases k
  · apply (transportTriangular_norm_integrable a b c).mono'
      (continuous_fst.comp (transportTriangular a b c).continuous).aestronglyMeasurable
    filter_upwards with p
    exact norm_fst_le _
  · apply (transportTriangular_norm_integrable a b c).mono'
      (continuous_snd.comp (transportTriangular a b c).continuous).aestronglyMeasurable
    filter_upwards with p
    exact norm_snd_le _

theorem transport_ray_fderiv_bound (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F) (p:ℝ×ℝ) (k:Bool):
    ‖fderiv ℝ F p (if k then (0,1) else (1,0))‖≤(K:ℝ):=by
  refine ((fderiv ℝ F p).le_opNorm _).trans ?_
  cases k <;> simpa [Prod.norm_def] using (norm_fderiv_le_of_lipschitz ℝ hF (x₀:=p))

theorem transport_ray_fderiv_measurable (F:ℝ×ℝ→ℂ) (a b c z:ℝ) (k:Bool):
    Measurable (fun p=>fderiv ℝ F (z • transportTriangular a b c p) (if k then (0,1) else (1,0))):=
  (measurable_fderiv_apply_const ℝ F _).comp ((transportTriangular a b c).continuous.const_smul z).measurable

theorem transport_ray_weighted_integrable (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hb:∀ p,‖F p‖≤A) (a b c z:ℝ) (k:Bool):
    Integrable (fun p=>(if k then (transportTriangular a b c p).2 else (transportTriangular a b c p).1) •
       F (z • transportTriangular a b c p)) transportNormalProd:=by
  let T:=transportTriangular a b c
  let X:=fun p=>if k then (T p).2 else (T p).1
  have hX:Continuous X:=by cases k <;> simp [X] <;> fun_prop
  apply ((transport_ray_coord_integrable a b c k).norm.const_mul A).mono'
    (hX.smul (hF.continuous.comp (T.continuous.const_smul z))).aestronglyMeasurable
  filter_upwards with p
  change ‖X p • F (z • T p)‖≤A*‖X p‖
  rw [norm_smul,mul_comm A]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem transport_ray_weighted_fderiv_integrable (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (a b c z:ℝ) (k l:Bool):
    Integrable (fun p=>(if k then (transportTriangular a b c p).2 else (transportTriangular a b c p).1) •
       fderiv ℝ F (z • transportTriangular a b c p) (if l then (0,1) else (1,0))) transportNormalProd:=by
  let T:=transportTriangular a b c
  let X:=fun p=>if k then (T p).2 else (T p).1
  have hX:Continuous X:=by cases k <;> simp [X] <;> fun_prop
  apply ((transport_ray_coord_integrable a b c k).norm.const_mul (K:ℝ)).mono'
    (hX.measurable.smul (transport_ray_fderiv_measurable F a b c z l)).aestronglyMeasurable
  filter_upwards with p
  change ‖X p • fderiv ℝ F (z • T p) (if l then (0,1) else (1,0))‖≤(K:ℝ)*‖X p‖
  rw [norm_smul,mul_comm (K:ℝ)]
  exact mul_le_mul_of_nonneg_left (transport_ray_fderiv_bound F K hF _ l) (norm_nonneg _)

theorem transport_ray_fderiv_integrable (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (a b c z:ℝ) (k:Bool):
    Integrable (fun p=>fderiv ℝ F (z • transportTriangular a b c p) (if k then (0,1) else (1,0))) transportNormalProd:=
  Integrable.of_bound (transport_ray_fderiv_measurable F a b c z k).aestronglyMeasurable (K:ℝ)
    (Eventually.of_forall (fun p=>transport_ray_fderiv_bound F K hF _ k))

theorem transport_ray_value_integrable (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F) (A:ℝ)
    (hb:∀ p,‖F p‖≤A) (a b c z:ℝ):
    Integrable (fun p=>F (z • transportTriangular a b c p)) transportNormalProd:=
  Integrable.of_bound (hF.continuous.comp ((transportTriangular a b c).continuous.const_smul z)).aestronglyMeasurable A
    (Eventually.of_forall (fun p=>hb _))
end YangEvenCuts
