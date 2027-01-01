import YangEvenCuts.SubsetTransportSelect
import YangEvenCuts.TransportCentralResidual
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {n:ℕ}

theorem subset_grade_lower_cap (w:Form (2*n) 2) (hw:IsUnit w) (R L:ℝ) (hR:0<R) (hL:0≤L)
    (j:ℕ) (hj:1≤j) (hjn:j≤n) (hκ:pairKappa n j≤L^2*R)
    (x:PlaneFock n) (hx:gradeProject (2*n) (2*j) x=x):
    ‖star (transportP w R) x‖≤L*‖x‖:=by
  obtain ⟨v,hv⟩:=transport_grade_fixed_exists x hx
  rw [transportP,star_star,normalizedLower_norm R hR,←hv]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hR)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  have H:‖twoFormLower w (gradeEmbed v)‖^2≤pairKappa n j*‖gradeEmbed v‖^2:=
    (pairAffine_homogeneous (by omega) hj hjn w hw v).2.2
  exact H.trans ((mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans_eq (by rw [mul_pow,mul_pow,Real.sq_sqrt hR.le]; ring))

theorem subset_grade_create_cap (w:Form (2*n) 2) (hw:IsUnit w) (R L:ℝ) (hR:0<R) (hL:0≤L)
    (j:ℕ) (hj:j<n) (hκ:pairKappa n (j+1)≤L^2*R)
    (x:PlaneFock n) (hx:gradeProject (2*n) (2*j) x=x):
    ‖transportP w R x‖≤L*‖x‖:=by
  obtain ⟨v,hv⟩:=transport_grade_fixed_exists x hx
  rw [←hv,transportP_scale,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),←div_eq_inv_mul]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hR)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  have H:=pairAffine_creation_cap hj w hw v
  exact H.trans ((mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans_eq (by rw [mul_pow,mul_pow,Real.sq_sqrt hR.le]; ring))

theorem subset_shift_B_residual (w:Form (2*n) 2) (hw:IsUnit w) (R eps:ℝ) (hR:0<R) (heps:0≤eps)
    (x:PlaneFock n) (hx:pairCentralProj (twoFormLower w) R eps x=x) (l:ℤ):
    ‖(transportB w R-1) (transportSlot w R l x)‖≤(eps+(l.natAbs:ℝ)/R)*‖x‖:=by
  have H:=transport_shift_E_bound w hw R eps 0 hR heps (by norm_num) x hx l
  simp only [transportE, mul_zero,add_zero,Complex.ofReal_one,one_smul,LinearMap.sub_apply,one_apply_eq_self] at H
  rw [LinearMap.sub_apply,one_apply_eq_self,norm_sub_rev]
  exact H

end YangEvenCuts
