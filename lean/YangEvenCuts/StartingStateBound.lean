import YangEvenCuts.StartingStateEven

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem startingState_product_bound {k l:ℕ} (U V u v:ℝ) (hU:0<U) (hV:0<V)
    (f:Form d k) (g:Form d l) (hk:Even k) (hl:Even l) :
    let A:=weightedA U V
    let B:=weightedB U V
    let w:=u*A*A+v*B*B
    let C:ℂ:=(((dilationG u)⁻¹:ℝ):ℂ)^(d-k)*(A:ℂ)^(2*k)*
      ((((dilationG v)⁻¹:ℝ):ℂ)^(d-l)*(B:ℂ)^(2*l))
    ‖C • wedgeFock (physicalCreationGaussian (fun _:Fin d=>w)) (squaredFock (gradeEmbed (wedge f g)))‖^2≤
      dilationG U^(d+d)*‖physicalStartingState u f‖^2*‖physicalStartingState v g‖^2 := by
  have H:=weightedWedge_even (d:=d+d) (fun _=>U) (fun _=>V)
    (physicalStartingState u f) (physicalStartingState v g) (fun _=>hU) (fun _=>hV)
    (physicalStartingState_even u f hk) (physicalStartingState_even v g hl)
  rw [physicalStartingState_product _ _ _ _ f g hk,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  exact H

end
end YangEvenCuts
