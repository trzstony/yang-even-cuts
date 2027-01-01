import YangEvenCuts.StartingStateBound

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem startingState_normalized_bound {k l:ℕ} (U V u v:ℝ) (hU:0<U) (hV:0<V)
    (f:Form d k) (g:Form d l) (hk:Even k) (hl:Even l) :
    let A:=weightedA U V
    let B:=weightedB U V
    let w:=u*A*A+v*B*B
    let C:ℂ:=(((dilationG u)⁻¹:ℝ):ℂ)^(d-k)*(A:ℂ)^(2*k)*
      ((((dilationG v)⁻¹:ℝ):ℂ)^(d-l)*(B:ℂ)^(2*l))
    ‖C‖^2*‖physicalStartingState w (wedge f g)‖^2≤
       ‖(((dilationG w)⁻¹:ℝ):ℂ)‖^(2*(d-(k+l)))*
       (dilationG U^(d+d)*‖physicalStartingState u f‖^2*‖physicalStartingState v g‖^2) := by
  let A:=weightedA U V
  let B:=weightedB U V
  let w:=u*A*A+v*B*B
  let C:ℂ:=(((dilationG u)⁻¹:ℝ):ℂ)^(d-k)*(A:ℂ)^(2*k)*
      ((((dilationG v)⁻¹:ℝ):ℂ)^(d-l)*(B:ℂ)^(2*l))
  let Q:=wedgeFock (physicalCreationGaussian (fun _:Fin d=>w)) (squaredFock (gradeEmbed (wedge f g)))
  have H:=startingState_product_bound U V u v hU hV f g hk hl
  change ‖C • Q‖^2≤_ at H
  rw [norm_smul,mul_pow] at H
  change ‖C‖^2*‖physicalStartingState w (wedge f g)‖^2≤_
  rw [physicalStartingState_factor]
  change ‖C‖^2*‖(((dilationG w)⁻¹:ℝ):ℂ)^(d-(k+l)) • Q‖^2≤_
  rw [norm_smul,mul_pow,norm_pow,← pow_mul,show (d-(k+l))*2=2*(d-(k+l)) by omega]
  rw [← mul_assoc,mul_comm (‖C‖^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left H (by positivity)

end
end YangEvenCuts
