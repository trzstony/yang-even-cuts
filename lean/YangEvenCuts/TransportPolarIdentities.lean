import YangEvenCuts.TransportPolarCross
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem transportAbs_nonneg (A:EndOp E) (x:E):
    0≤(Inner.inner ℂ x (transportAbs A x)).re:=by
  unfold transportAbs
  rw [spectralDiag_quadratic]
  positivity

theorem transportAbs_support (A:EndOp E) :
    transportAbs A*transportSupport A=transportAbs A := by
  unfold transportAbs transportSupport
  rw [spectralDiag_mul]
  apply spectralDiag_congr
  intro i
  simp only [add_sub_cancel_right]
  by_cases h:0<gramEigenvalues A i
  · simp [h]
  · have hz:gramEigenvalues A i=0:=le_antisymm (le_of_not_gt h) (gramEigenvalues_nonneg A i)
    simp [hz]

theorem transport_gram_support (A:EndOp E) :
    (star A*A)*transportSupport A=star A*A := by
  rw [transport_gram_diag,transportSupport,spectralDiag_mul]
  apply spectralDiag_congr
  intro i
  simp only [add_sub_cancel_right]
  by_cases h:0<gramEigenvalues A i
  · simp [h]
  · have hz:gramEigenvalues A i=0:=le_antisymm (le_of_not_gt h) (gramEigenvalues_nonneg A i)
    simp [hz]

theorem transport_A_support (A:EndOp E) : A*transportSupport A=A := by
  apply LinearMap.ext
  intro x
  have he:star A*A*(transportSupport A-1)=0:=by
    rw [mul_sub,transport_gram_support,mul_one,sub_self]
  let y:=(transportSupport A-1) x
  have hzero:(star A*A) y=0:=by
    have h:=congrArg (fun T:EndOp E=>T x) he
    exact h
  have hn:‖A y‖^2=0:=by
    have h:(Inner.inner ℂ y ((star A*A) y)).re=‖A y‖^2:=by
      rw [mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
      exact inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [hzero,inner_zero_right,Complex.zero_re] at h
    exact h.symm
  have hz:A y=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  change A (transportSupport A x-x)=0 at hz
  rw [map_sub,sub_eq_zero] at hz
  exact hz

theorem transport_polar_factor (A:EndOp E) :
    transportPolar A*transportAbs A=A := by
  unfold transportPolar
  rw [mul_assoc,transportAbsInv_mul,transport_A_support]

theorem transport_polar_target (A:EndOp E) :
    transportPolar A*star (transportPolar A)=transportSupport (star A) := by
  have h:=transportPolar_star_mul (star A)
  rw [←transportPolar_adjoint,star_star] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem transportAbs_intertwine_polar (A:EndOp E) :
    transportAbs (star A)*transportPolar A=transportPolar A*transportAbs A := by
  rw [←transport_raise_polar_star,mul_assoc,transportPolar_star_mul,transport_A_support,transport_polar_factor]
end
end YangEvenCuts
