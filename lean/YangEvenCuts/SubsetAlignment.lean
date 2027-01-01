import YangEvenCuts.SubsetCentralOperators
import YangEvenCuts.SubsetAlignmentNumeric
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {n:ℕ}

theorem subset_split_lower_bound (w v:Form (2*n) 2) (hw:IsUnit w) (hv:IsUnit v)
    (x y:PlaneFock n) (hy:‖y‖=1) (R d B C:ℝ) (hR:0<R) (hd:0≤d) (hB:0≤B) (hC:0≤C)
    (hpair:‖twoFormLower v x-(d:ℂ) • y‖≤B)
    (hperp:∀ z:Form (2*n) 2,IsUnit z→inner z v=0→‖twoFormLower z x‖≤C):
    let a:=inner v w
    let z:=w-a • v
    ‖star (transportP w R) x‖≤‖a‖*(d/Real.sqrt R)+
      (B+C*Real.sqrt (normSq z))/Real.sqrt R:=by
  dsimp only
  let a:=inner v w
  let z:=w-a • v
  obtain ⟨hsplit,hz,hNz⟩:=subset_unit_split w v hw hv
  change w=a • v+z at hsplit
  change inner z v=0 at hz
  change normSq z=1-‖a‖^2 at hNz
  have hnorm:‖a‖≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    nlinarith [normSq_nonneg z]
  have h1:‖twoFormLower v x‖≤d+B:=by
    have H:=norm_add_le (twoFormLower v x-(d:ℂ) • y) ((d:ℂ) • y)
    rw [sub_add_cancel,norm_smul,hy,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] at H
    linarith
  have h2:=subset_perp_rescale v x C hC hperp z hz
  have h3:‖twoFormLower w x‖≤‖a‖*(d+B)+C*Real.sqrt (normSq z):=by
    conv_lhs => rw [hsplit]
    rw [twoFormLower_add,twoFormLower_smul,LinearMap.add_apply,LinearMap.smul_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_star]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
  rw [transportP,star_star,normalizedLower_norm R hR]
  have H:=div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg R)
  change _≤‖a‖*(d/Real.sqrt R)+(B+C*Real.sqrt (normSq z))/Real.sqrt R
  apply H.trans
  have J:=mul_le_of_le_one_left hB hnorm
  rw [show (‖a‖*(d+B)+C*Real.sqrt (normSq z))/Real.sqrt R=
      ‖a‖*(d/Real.sqrt R)+(‖a‖*B+C*Real.sqrt (normSq z))/Real.sqrt R by ring]
  have H0:=div_le_div_of_nonneg_right (show ‖a‖*B+C*Real.sqrt (normSq z)≤B+C*Real.sqrt (normSq z) by linarith) (Real.sqrt_nonneg R)
  linarith

theorem subset_split_alignment (w v:Form (2*n) 2) (hw:IsUnit w) (hv:IsUnit v)
    (x y:PlaneFock n) (hy:‖y‖=1) (R d B C δ η:ℝ) (hR:0<R) (hd:0≤d) (hB:0≤B) (hC:0≤C)
    (hδ:0≤δ) (hη:0≤η) (hscale:d/Real.sqrt R≤1+δ)
    (hpair:‖twoFormLower v x-(d:ℂ) • y‖≤B)
    (hperp:∀ z:Form (2*n) 2,IsUnit z→inner z v=0→‖twoFormLower z x‖≤C)
    (hnear:1-η≤‖star (transportP w R) x‖^2):
    normSq (w-inner v w • v)≤2*(η+δ+(B+C)/Real.sqrt R):=by
  let a:=inner v w
  let z:=w-a • v
  obtain ⟨hsplit,hz,hNz⟩:=subset_unit_split w v hw hv
  change normSq z=1-‖a‖^2 at hNz
  have hnorm:‖a‖≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    nlinarith [normSq_nonneg z]
  have hzs:Real.sqrt (normSq z)≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    rw [Real.sq_sqrt (normSq_nonneg _),one_pow,hNz]
    linarith [sq_nonneg ‖a‖]
  have H:=subset_split_lower_bound w v hw hv x y hy R d B C hR hd hB hC hpair hperp
  dsimp only at H
  change _≤‖a‖*(d/Real.sqrt R)+(B+C*Real.sqrt (normSq z))/Real.sqrt R at H
  have H2:‖star (transportP w R) x‖≤‖a‖*(d/Real.sqrt R)+(B+C)/Real.sqrt R := by
    apply H.trans
    have H0:=mul_le_of_le_one_right hC hzs
    have H1:=div_le_div_of_nonneg_right (show B+C*Real.sqrt (normSq z)≤B+C by linarith) (Real.sqrt_nonneg R)
    linarith
  have H3:=subset_alignment_numeric ‖a‖ (d/Real.sqrt R) ‖star (transportP w R) x‖ δ ((B+C)/Real.sqrt R) η
    (norm_nonneg _) hnorm (by positivity) hscale (norm_nonneg _) hδ (by positivity) hη H2 hnear
  change normSq z≤_
  rw [hNz]
  exact H3.2

end YangEvenCuts
