import YangEvenCuts.SubsetPerpendicular
import YangEvenCuts.SubsetCreationBound
import YangEvenCuts.SubsetGradeOperator
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {n:ℕ}

theorem subset_unit_split (w v:Form (2*n) 2) (hw:IsUnit w) (hv:IsUnit v):
    let a:=inner v w
    let z:=w-a • v
    w=a • v+z ∧ inner z v=0 ∧ normSq z=1-‖a‖^2:=by
  let a:=inner v w
  let z:=w-a • v
  let V:=gradeEmbed v
  let W:=gradeEmbed w
  have hZ:gradeEmbed z=W-a • V:=by
    unfold z W V
    rw [sub_eq_add_neg,←neg_one_smul ℂ (a • v),gradeEmbed_add,gradeEmbed_smul,gradeEmbed_smul,neg_one_smul,sub_eq_add_neg]
  have hV:‖V‖^2=1:=by rw [gradeEmbed_norm]; exact hv
  have hW:‖W‖^2=1:=by rw [gradeEmbed_norm]; exact hw
  have hav:Inner.inner ℂ V W=a:=gradeEmbed_inner v w
  have hvv:Inner.inner ℂ V V=1:=by
    have hVN:‖V‖=1:=le_antisymm (le_of_sq_le_sq (by nlinarith only [hV]) zero_le_one) (le_of_sq_le_sq (by nlinarith only [hV]) (norm_nonneg _))
    rw [inner_self_eq_norm_sq_to_K,hVN]
    norm_num
  have horth:Inner.inner ℂ V (W-a • V)=0:=by rw [inner_sub_right,inner_smul_right,hav,hvv,mul_one,sub_self]
  have horth':Inner.inner ℂ (W-a • V) V=0:=by
    rw [←inner_conj_symm,horth,map_zero]
  refine ⟨by abel,?_,?_⟩
  · rw [←gradeEmbed_inner,hZ]
    exact horth'
  · rw [←gradeEmbed_norm,hZ]
    have HH:W=a • V+(W-a • V):=by abel
    have H:=norm_add_sq (𝕜:=ℂ) (a • V) (W-a • V)
    rw [inner_smul_left,horth,mul_zero,norm_smul,mul_pow,hV,mul_one,←HH,hW] at H
    simp at H
    linarith

theorem subset_perp_rescale (w:Form (2*n) 2) (x:PlaneFock n) (C:ℝ) (hC:0≤C)
    (h:∀ z:Form (2*n) 2,IsUnit z→inner z w=0→‖twoFormLower z x‖≤C)
    (z:Form (2*n) 2) (hz:inner z w=0):
    ‖twoFormLower z x‖≤C*Real.sqrt (normSq z):=by
  by_cases hzero:normSq z=0
  · have hz':z=0:=by funext I; exact (normSq_eq_zero_iff z).mp hzero I
    rw [hz',twoFormLower_zero,LinearMap.zero_apply,norm_zero]
    positivity
  · let c:=Real.sqrt (normSq z)
    have hc:0<c:=Real.sqrt_pos.2 (lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hzero))
    let u:=normForm z
    have hu:IsUnit u:=normForm_unit z (lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hzero))
    have he:z=(c:ℂ) • u:=by
      funext I
      unfold u normForm
      change z I=(c:ℂ)*(((c⁻¹:ℝ):ℂ)*z I)
      rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hc.ne',Complex.ofReal_one,one_mul]
    have hz':inner u w=0:=by
      rw [←gradeEmbed_inner] at hz ⊢
      have H:gradeEmbed z=(c:ℂ) • gradeEmbed u:=by rw [←gradeEmbed_smul,←he]
      rw [H,inner_smul_left,Complex.conj_ofReal] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hc.ne')
    have H:=h u hu hz'
    conv_lhs => rw [he]
    rw [twoFormLower_smul,LinearMap.smul_apply,norm_smul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left H hc.le).trans_eq (mul_comm _ _)

theorem subset_perp_creation_rescale (w:Form (2*n) 2) (x:PlaneFock n) (C:ℝ) (hC:0≤C) (hx:‖x‖=1)
    (h:∀ z:Form (2*n) 2,IsUnit z→inner z w=0→‖twoFormLower z x‖≤C)
    (z:Form (2*n) 2) (hz:inner z w=0):
    ‖star (twoFormLower z) x‖≤Real.sqrt (C^2+1)*Real.sqrt (normSq z):=by
  by_cases hzero:normSq z=0
  · have hz':z=0:=by funext I; exact (normSq_eq_zero_iff z).mp hzero I
    rw [hz',twoFormLower_zero,star_zero,LinearMap.zero_apply,norm_zero]
    positivity
  · let c:=Real.sqrt (normSq z)
    have hc:0<c:=Real.sqrt_pos.2 (lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hzero))
    let u:=normForm z
    have hu:IsUnit u:=normForm_unit z (lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hzero))
    have he:z=(c:ℂ) • u:=by
      funext I
      unfold u normForm
      change z I=(c:ℂ)*(((c⁻¹:ℝ):ℂ)*z I)
      rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hc.ne',Complex.ofReal_one,one_mul]
    have hz':inner u w=0:=by
      rw [←gradeEmbed_inner] at hz ⊢
      have H:gradeEmbed z=(c:ℂ) • gradeEmbed u:=by rw [←gradeEmbed_smul,←he]
      rw [H,inner_smul_left,Complex.conj_ofReal] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hc.ne')
    have H:=subset_creation_bound u hu x
    rw [hx,one_pow] at H
    have HH:‖star (twoFormLower u) x‖≤Real.sqrt (C^2+1):=by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      exact H.trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (h u hu hz') 2) _)
    conv_lhs => rw [he]
    rw [twoFormLower_smul,star_smul,star_star,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left HH hc.le).trans_eq (mul_comm _ _)

end YangEvenCuts
