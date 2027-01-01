import YangEvenCuts.SubsetFrameOperators
import YangEvenCuts.BandWordAnalytic
import YangEvenCuts.TwoFormCommutator
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
variable {n:ℕ}

theorem subset_creation_bound (w:Form (2*n) 2) (hw:IsUnit w) (x:PlaneFock n):
    ‖star (twoFormLower w) x‖^2≤‖twoFormLower w x‖^2+‖x‖^2:=by
  have H:=alLetter_quadratic (twoFormLower w) (twoFormLower_commutator_bound w hw) true x
  change ‖star (twoFormLower w) x‖^2≤_ at H
  have he: (Inner.inner ℂ x ((alN (twoFormLower w)+1) x)).re=‖twoFormLower w x‖^2+‖x‖^2:=by
    rw [LinearMap.add_apply,inner_add_right,Complex.add_re,one_apply_eq_self,alN,mul_apply_eq_comp,
      LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    exact congrArg₂ (·+·) (inner_self_eq_norm_sq (𝕜:=ℂ) _) (inner_self_eq_norm_sq (𝕜:=ℂ) _)
  rwa [he] at H

end YangEvenCuts
