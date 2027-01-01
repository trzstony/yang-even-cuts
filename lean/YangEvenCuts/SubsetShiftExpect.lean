import YangEvenCuts.SubsetGradeOperator
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem subset_expect_from_residual (P:EndOp E) (x q:E) (ζ:ℂ) (L η d:ℝ)
    (hL:0≤L) (hη:0≤η) (hd:0≤d) (hx:‖x‖≤1) (hnq:‖q‖=1) (hζ:‖ζ‖=1)
    (hres':‖(P*star P-1) x‖≤η) (hclose:‖x-ζ • q‖≤d)
    (hxL:‖star P x‖≤L) (hqL:‖star P q‖≤L)
    (hdif:‖star P x-star P (ζ • q)‖≤L*d):
    1-2*d-η-2*L^2*d≤‖star P q‖^2:=by
  have hquad:(Inner.inner ℂ x ((P*star P-1) x)).re=‖star P x‖^2-‖x‖^2:=by
    rw [LinearMap.sub_apply,one_apply_eq_self,inner_sub_right,Complex.sub_re]
    rw [mul_apply_eq_comp]
    have he:=LinearMap.adjoint_inner_right (star P) x (star P x)
    rw [←LinearMap.star_eq_adjoint,star_star] at he
    change (Inner.inner ℂ x (P (star P x))).re-(Inner.inner ℂ x x).re=_
    rw [he]
    exact congrArg₂ (·-·) (inner_self_eq_norm_sq (𝕜:=ℂ) _) (inner_self_eq_norm_sq (𝕜:=ℂ) _)
  have hquad':|‖star P x‖^2-‖x‖^2|≤η:=by
    rw [←hquad]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      exact (mul_le_mul_of_nonneg_left hres' (norm_nonneg _)).trans (mul_le_of_le_one_left (by positivity) hx)))
  have hnq':‖ζ • q‖=1:=by rw [norm_smul,hζ,hnq,mul_one]
  have hNX':1-d≤‖x‖:=by have H:=abs_norm_sub_norm_le x (ζ • q); rw [hnq',abs_le] at H; linarith
  have hNX2:1-2*d≤‖x‖^2:=by nlinarith [sq_nonneg (1-‖x‖)]
  have hdist:=abs_norm_sub_norm_le (star P x) (star P (ζ • q))
  rw [map_smul] at hdif
  rw [map_smul,norm_smul,hζ,one_mul] at hdist
  have habs:|‖star P x‖-‖star P q‖|≤L*d:=hdist.trans hdif
  have hsq:|‖star P x‖^2-‖star P q‖^2|≤2*L^2*d:=by
    rw [show ‖star P x‖^2-‖star P q‖^2=(‖star P x‖-‖star P q‖)*(‖star P x‖+‖star P q‖) by ring,abs_mul,
      abs_of_nonneg (by positivity :0≤‖star P x‖+‖star P q‖)]
    have H:=mul_le_mul habs (show ‖star P x‖+‖star P q‖≤2*L by linarith) (by positivity) (by positivity :0≤L*d)
    exact H.trans_eq (by ring)
  rw [abs_le] at hquad' hsq
  linarith

end
end YangEvenCuts
