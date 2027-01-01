import YangEvenCuts.SubsetAlignment
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {n:ℕ}

theorem subset_shift_pair_residual (w v:Form (2*n) 2) (hw:IsUnit w) (hv:IsUnit v)
    (x y:PlaneFock n) (hx:‖x‖=1) (R d B C:ℝ) (hR:0<R) (hd:0≤d) (hB:0≤B) (hC:0≤C)
    (hcreate:star (twoFormLower v) x=(d:ℂ) • y)
    (hlower:‖twoFormLower v y-(d:ℂ) • x‖≤B)
    (hperpx:∀ z:Form (2*n) 2,IsUnit z→inner z v=0→‖twoFormLower z x‖≤C)
    (hperpy:∀ z:Form (2*n) 2,IsUnit z→inner z v=0→‖twoFormLower z y‖≤C):
    let a:=inner v w
    let z:=w-a • v
    let b:=a*((d/Real.sqrt R:ℝ):ℂ)
    ‖transportP w R x-b • y‖≤Real.sqrt (C^2+1)*Real.sqrt (normSq z)/Real.sqrt R ∧
      ‖star (transportP w R) y-star b • x‖≤(B+C*Real.sqrt (normSq z))/Real.sqrt R:=by
  dsimp only
  let a:=inner v w
  let z:=w-a • v
  let b:=a*((d/Real.sqrt R:ℝ):ℂ)
  let c:=Real.sqrt R
  have hc:0<c:=Real.sqrt_pos.2 hR
  have hc':(c:ℂ)≠0:=by exact_mod_cast hc.ne'
  obtain ⟨hsplit,hz,hNz⟩:=subset_unit_split w v hw hv
  change w=a • v+z at hsplit
  change inner z v=0 at hz
  change normSq z=1-‖a‖^2 at hNz
  have hnorm:‖a‖≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    nlinarith [normSq_nonneg z]
  have Hx:=subset_perp_creation_rescale v x C hC hx hperpx z hz
  have Hy:=subset_perp_rescale v y C hC hperpy z hz
  have hb: b=(((c⁻¹:ℝ):ℂ)*a*(d:ℂ)):=by unfold b c; push_cast; ring
  have hbc:star b=(((c⁻¹:ℝ):ℂ)*star a*(d:ℂ)):=by
    rw [hb,star_mul,star_mul]
    simp only [Complex.star_def,Complex.conj_ofReal]
    ring
  have hcreate':transportP w R x-b • y=(((c⁻¹:ℝ):ℂ)) • star (twoFormLower z) x:=by
    rw [transportP_scale]
    conv_lhs => rw [hsplit]
    rw [twoFormLower_add,twoFormLower_smul,star_add,star_smul,star_star,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,hcreate,
      smul_add,smul_smul,smul_smul,hb]
    abel
  have hlower':star (transportP w R) y-star b • x=
      (((c⁻¹:ℝ):ℂ)) • (star a • (twoFormLower v y-(d:ℂ) • x)+twoFormLower z y):=by
    rw [transportP,star_star,normalizedLower]
    conv_lhs => rw [hsplit]
    rw [twoFormLower_add,twoFormLower_smul]
    simp only [LinearMap.smul_apply,LinearMap.add_apply,smul_sub,smul_add,smul_smul,hbc]
    change _=_
    simp only [c,mul_assoc]
    abel
  refine ⟨?_,?_⟩
  · change ‖transportP w R x-b • y‖≤_
    rw [hcreate',norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le),←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right Hx hc.le
  · change ‖star (transportP w R) y-star b • x‖≤_
    rw [hlower',norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le),←div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ hc.le
    have H:=norm_add_le (star a • (twoFormLower v y-(d:ℂ) • x)) (twoFormLower z y)
    rw [norm_smul,norm_star] at H
    exact H.trans (add_le_add ((mul_le_mul_of_nonneg_left hlower (norm_nonneg _)).trans (mul_le_of_le_one_left hB hnorm)) Hy)

end YangEvenCuts
