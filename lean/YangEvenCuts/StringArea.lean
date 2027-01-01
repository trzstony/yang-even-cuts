import YangEvenCuts.StringNormalized
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def stringArea (x y:E):ℝ:=
    ‖x‖^2*‖y‖^2-‖Inner.inner ℂ x y‖^2

theorem stringArea_nonneg (x y:E):0≤stringArea x y:=by
  have H:=pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) x y) 2
  rw [mul_pow] at H
  exact sub_nonneg.mpr H

theorem stringArea_le (x y:E):stringArea x y≤‖x‖^2*‖y‖^2:=sub_le_self _ (sq_nonneg _)

theorem stringArea_gram (x y:E):stringArea x y=
    (Inner.inner ℂ x x*Inner.inner ℂ y y-Inner.inner ℂ x y*Inner.inner ℂ y x).re:=by
  unfold stringArea
  rw [←inner_conj_symm (𝕜:=ℂ) x y,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  rw [RCLike.norm_conj,RCLike.conj_mul]
  simp only [←RCLike.ofReal_pow,←RCLike.ofReal_mul,←RCLike.ofReal_sub]
  rfl

theorem stringArea_symm (x y:E):stringArea x y=stringArea y x:=by
  rw [stringArea_gram,stringArea_gram,mul_comm (Inner.inner ℂ y y),mul_comm (Inner.inner ℂ y x)]

theorem stringArea_shear (x y:E) (a:ℂ):stringArea x (y-a • x)=stringArea x y:=by
  rw [stringArea_gram,stringArea_gram]
  congr 1
  simp only [inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left]
  ring

theorem stringArea_orthogonal (x y:E) (h:Inner.inner ℂ x y=0):stringArea x y=‖x‖^2*‖y‖^2:=by
  simp [stringArea,h]

theorem stringArea_zero_right (x:E):stringArea x 0=0:=by simp [stringArea]

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A direct Gram determinant proof of the exterior-square contraction.
This does not require existence of normalized singular vectors in small grades. -/
theorem stringArea_map_bound (A:E→ₗ[ℂ] F) (S:Submodule ℂ E) (e:E) (b:ℝ) (hb:0≤b)
    (hA:∀ x∈S,‖A x‖≤‖x‖)
    (hB:∀ x∈S,Inner.inner ℂ e x=0→‖A x‖^2≤b*‖x‖^2)
    (x y:E) (hx:x∈S) (hy:y∈S):
    stringArea (A x) (A y)≤b*stringArea x y:=by
  have H (u w:E) (hu:u∈S) (hw:w∈S) (h:Inner.inner ℂ e w=0):
       stringArea (A u) (A w)≤b*stringArea u w:=by
    by_cases hw0:w=0
    · simp [hw0,stringArea_zero_right]
    let c:=Inner.inner ℂ w u / Inner.inner ℂ w w
    let u':=u-c • w
    have huh:u'∈S:=S.sub_mem hu (S.smul_mem c hw)
    have hd:Inner.inner ℂ w w≠0:=by
      rw [inner_self_eq_norm_sq_to_K]
      exact pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
    have hp:Inner.inner ℂ w u'=0:=by
      dsimp [u',c]
      rw [inner_sub_right,inner_smul_right,div_mul_cancel₀ _ hd,sub_self]
    have he:stringArea u w=‖u'‖^2*‖w‖^2:=by
      rw [stringArea_symm,←stringArea_shear w u c,stringArea_orthogonal _ _ hp,mul_comm]
    have hE:stringArea (A u) (A w)=stringArea (A u') (A w):=by
      rw [stringArea_symm,←stringArea_shear (A w) (A u) c]
      unfold u'
      rw [map_sub,map_smul,stringArea_symm]
    rw [he,hE]
    have HH:=pow_le_pow_left₀ (norm_nonneg _) (hA u' huh) 2
    have Hh:=hB w hw h
    calc
      _≤‖A u'‖^2*‖A w‖^2:=stringArea_le _ _
      _≤‖u'‖^2*(b*‖w‖^2):=mul_le_mul HH Hh (sq_nonneg _) (sq_nonneg _)
      _=_:=by ring
  by_cases hx0:Inner.inner ℂ e x=0
  · rw [stringArea_symm (A x),stringArea_symm x]
    exact H y x hy hx hx0
  · let c:=Inner.inner ℂ e y/Inner.inner ℂ e x
    let y':=y-c • x
    have hy':y'∈S:=S.sub_mem hy (S.smul_mem c hx)
    have he:Inner.inner ℂ e y'=0:=by
      dsimp [y',c]
      rw [inner_sub_right,inner_smul_right,div_mul_cancel₀ _ hx0,sub_self]
    have HA:=H x y' hx hy' he
    unfold y' at HA
    rw [map_sub,map_smul,stringArea_shear,stringArea_shear] at HA
    exact HA

end
end YangEvenCuts
