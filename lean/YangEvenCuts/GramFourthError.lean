import YangEvenCuts.GramMomentError

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem gram_centered_residual (A:EndOp E) (R m δ:ℝ) (hR:0<R) (hm:0≤m) (hδ:0≤δ)
    (hRδ:1/Real.sqrt R≤δ) (x:E) (hx:‖x‖=1)
    (hsecond:‖(normalizedGramD A R - (m:ℂ) • 1) x‖≤δ)
    (hfourth:‖(((normalizedGramD A R - (m:ℂ) • 1)^2 : EndOp E)) x‖≤δ^2) :
    ‖((R⁻¹:ℝ):ℂ) • alN A x - (((‖A x‖/Real.sqrt R)^2:ℝ):ℂ) • x‖≤
      4*δ*(‖A x‖/Real.sqrt R)+10*δ^2 := by
  let D := normalizedGramD A R
  let T := D-(m:ℂ) • (1:EndOp E)
  let b := ‖A x‖/Real.sqrt R
  have hb : 0≤b := by dsimp [b]; positivity
  have h1 : ‖T x‖≤δ := hsecond
  have h2 : ‖(T*T) x‖≤δ^2 := by rw [← pow_two]; exact hfourth
  have hid : D (D x) - ((m^2:ℝ):ℂ) • x = (T*T) x + ((2*m:ℝ):ℂ) • T x := by
    simp only [T,mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
      map_sub,map_smul,smul_sub,smul_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
    module
  have hres : ‖D (D x)-((m^2:ℝ):ℂ) • x‖≤δ^2+2*m*δ := by
    rw [hid]
    calc
      _ ≤ ‖(T*T) x‖+‖((2*m:ℝ):ℂ) • T x‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hnorm : ‖D x‖^2=b^2+R⁻¹ := by
    unfold D b
    rw [normalizedGramD_norm_sq _ _ hR,hx,div_pow,Real.sq_sqrt hR.le]
    ring
  have hq : (Inner.inner ℂ x (D (D x)-((m^2:ℝ):ℂ) • x)).re=b^2+R⁻¹-m^2 := by
    rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    have hD : Inner.inner ℂ x (D (D x))=Inner.inner ℂ (D x) (D x) :=
      (spectralDiag_inner A _ x (D x)).symm
    rw [hD,show (Inner.inner ℂ (D x) (D x)).re=‖D x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
      show (Inner.inner ℂ x x).re=‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,hx,hnorm]
    ring
  have hscalar : |b^2+R⁻¹-m^2|≤δ^2+2*m*δ := by
    rw [← hq]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm x _).trans (by rw [hx,one_mul]; exact hres))
  have hid' : ((R⁻¹:ℝ):ℂ) • alN A x - ((b^2:ℝ):ℂ) • x =
      (D (D x)-((m^2:ℝ):ℂ) • x)-((b^2+R⁻¹-m^2:ℝ):ℂ) • x := by
    have he := congrArg (fun M:EndOp E => M x) (normalizedGramD_sq A R hR)
    simp only [mul_apply_eq_comp,LinearMap.smul_apply,LinearMap.add_apply,one_apply_eq_self] at he
    change D (D x)=_ at he
    rw [he]
    simp only [smul_add,Complex.ofReal_sub,Complex.ofReal_add]
    module
  have hbcenter := gram_center_comparison A R m δ hR hm hδ hRδ x hx hsecond
  change |b-m|≤2*δ at hbcenter
  have hmle : m≤b+2*δ := by linarith [(abs_le.mp hbcenter).1]
  change ‖((R⁻¹:ℝ):ℂ) • alN A x - ((b^2:ℝ):ℂ) • x‖≤4*δ*b+10*δ^2
  rw [hid']
  calc
    _ ≤ ‖D (D x)-((m^2:ℝ):ℂ) • x‖+‖((b^2+R⁻¹-m^2:ℝ):ℂ) • x‖ := norm_sub_le _ _
    _ ≤ 2*(δ^2+2*m*δ) := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,hx,mul_one]
      linarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hmle hδ]

end
end YangEvenCuts
