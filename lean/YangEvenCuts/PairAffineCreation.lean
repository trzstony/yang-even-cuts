import YangEvenCuts.PairAffineHomogeneous
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n m:ℕ}
theorem pairAffine_creation_cap (hmn:m<n) (w:Form (2*n) 2) (hw:IsUnit w)
    (v:Form (2*n) (2*m)) :
    ‖star (twoFormLower w) (gradeEmbed v)‖^2≤pairKappa n (m+1)*‖gradeEmbed v‖^2 := by
  let A:=twoFormLower w
  let x:=gradeEmbed v
  let y:=star A x
  let u:Form (2*n) (2*(m+1)):=regrade (by omega) (wedge w v)
  have hy:gradeEmbed u=y:=by
    dsimp [u,y,x,A]
    rw [gradeEmbed_regrade,twoForm_creation_grade]
  have hcap:‖A y‖^2≤pairKappa n (m+1)*‖y‖^2:=by
    rw [←hy]
    exact (pairAffine_homogeneous (by omega) (by omega) (by omega) w hw u).2.2
  have hxy:(Inner.inner ℂ x (A y)).re=‖y‖^2:=by
    rw [←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint]
    change (Inner.inner ℂ y y).re=_
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have hcs:=norm_inner_le_norm (𝕜:=ℂ) x (A y)
  have hle:‖y‖^2≤‖x‖*‖A y‖:=by
    rw [←hxy]
    exact (Complex.re_le_norm _).trans hcs
  have hk:0≤pairKappa n (m+1):=by
    unfold pairKappa
    have h:((m+1:ℕ):ℝ)≤n:=by exact_mod_cast (show m+1≤n by omega)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  by_cases hz:‖y‖=0
  · rw [show ‖star (twoFormLower w) (gradeEmbed v)‖=0 from hz]
    simp only [zero_pow (by decide : 2≠0)]; exact mul_nonneg hk (sq_nonneg _)
  · have hp:0<‖y‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hl:=pow_le_pow_left₀ (sq_nonneg _) hle 2
    rw [mul_pow] at hl
    have hh:=mul_le_mul_of_nonneg_left hcap (sq_nonneg ‖x‖)
    have ht:‖y‖^2*‖y‖^2≤(pairKappa n (m+1)*‖x‖^2)*‖y‖^2:=by
      nlinarith only [hl,hh]
    exact (le_of_mul_le_mul_right ht (by positivity))
end
end YangEvenCuts
