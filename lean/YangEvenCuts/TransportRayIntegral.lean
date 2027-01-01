import YangEvenCuts.TransportSteinCorrelated
import Mathlib.Analysis.Calculus.ParametricIntegral
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option maxHeartbeats 500000

theorem transportTriangular_scale (a b c z:ℝ) (p:ℝ×ℝ):
    z • transportTriangular a b c p=transportTriangular (z*a) (z*b) (z*c) p:=by
  simp only [transportTriangular_apply,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp <;> ring

theorem transportNormalProd_norm_integrable:Integrable (fun p:ℝ×ℝ=>‖p‖) transportNormalProd:=by
  have h₁:Integrable (fun p:ℝ×ℝ=>p.1) transportNormalProd:=transport_standard_gaussian_id_integrable.comp_fst _
  have h₂:Integrable (fun p:ℝ×ℝ=>p.2) transportNormalProd:=transport_standard_gaussian_id_integrable.comp_snd _
  apply (h₁.norm.add h₂.norm).mono' continuous_norm.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem transportTriangular_norm_integrable (a b c:ℝ):
    Integrable (fun p=>‖transportTriangular a b c p‖) transportNormalProd:=by
  let T:=transportTriangular a b c
  apply (transportNormalProd_norm_integrable.const_mul ‖T‖).mono'
    (continuous_norm.comp T.continuous).aestronglyMeasurable
  filter_upwards with p
  change |‖T p‖|≤_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact T.le_opNorm p

theorem transport_ray_integral_hasDeriv (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hb:∀ p,‖F p‖≤A) (a b c z:ℝ) (ha:a≠0) (hc:c≠0) (hz:z≠0):
    let T:=transportTriangular a b c
    HasDerivAt (fun t:ℝ=>∫ p,F (t • T p) ∂transportNormalProd)
      (∫ p,fderiv ℝ F (z • T p) (T p) ∂transportNormalProd) z:=by
  dsimp only
  let T:=transportTriangular a b c
  let D:=fun p:ℝ×ℝ=>fderiv ℝ F (z • T p) (T p)
  have hmeas (t:ℝ):AEStronglyMeasurable (fun p=>F (t • T p)) transportNormalProd:=
    (hF.continuous.comp (T.continuous.const_smul t)).aestronglyMeasurable
  have hD:Measurable D:=by
    have he:D=(fun p=>(T p).1 • fderiv ℝ F (z • T p) (1,0)+(T p).2 • fderiv ℝ F (z • T p) (0,1)):=by
      funext p
      exact transport_fderiv_decomp F _ _ _
    rw [he]
    exact ((continuous_fst.comp T.continuous).measurable.smul
      ((measurable_fderiv_apply_const ℝ F (1,0)).comp (T.continuous.const_smul z).measurable)).add
      ((continuous_snd.comp T.continuous).measurable.smul
      ((measurable_fderiv_apply_const ℝ F (0,1)).comp (T.continuous.const_smul z).measurable)
      )
  have hae:∀ᵐ p ∂transportNormalProd,DifferentiableAt ℝ F (z • T p):=by
    simp only [T,transportTriangular_scale]
    exact transportTriangular_ae_diff F K hF (z*a) (z*b) (z*c) (mul_ne_zero hz ha) (mul_ne_zero hz hc)
  have hdiff:∀ᵐ p ∂transportNormalProd,HasDerivAt (fun t:ℝ=>F (t • T p)) (D p) z:=by
    filter_upwards [hae] with p hp
    simpa [D,Function.comp_def] using hp.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).smul_const (T p))
  have hlip:∀ᵐ p ∂transportNormalProd,LipschitzOnWith
      (Real.nnabs ((K:ℝ)*‖T p‖)) (fun t:ℝ=>F (t • T p)) univ:=by
    filter_upwards with p
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh:=hF.dist_le_mul (x • T p) (y • T p)
    rw [dist_eq_norm,dist_eq_norm,←sub_smul,norm_smul] at hh
    rw [Real.coe_nnabs,abs_of_nonneg (by positivity),dist_eq_norm]
    calc
      _≤(K:ℝ)*(‖x-y‖*‖T p‖):=hh
      _=_:=by rw [dist_eq_norm]; ring
  have hh:=hasDerivAt_integral_of_dominated_loc_of_lip
    (F:=fun t p=>F (t • T p)) (F':=D) (bound:=fun p=>(K:ℝ)*‖T p‖)
    (s:=univ) (by simp : (univ:Set ℝ)∈𝓝 z) (Eventually.of_forall hmeas)
    (Integrable.of_bound (hmeas z) A (Eventually.of_forall (fun p=>hb _)))
    hD.aestronglyMeasurable hlip ((transportTriangular_norm_integrable a b c).const_mul (K:ℝ)) hdiff
  exact hh.2
end YangEvenCuts
