import YangEvenCuts.SpectralDiagAlgebra
import YangEvenCuts.SpectralCommute
import YangEvenCuts.ConjugationResidual

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def transportAbs (A:EndOp E):EndOp E:=spectralDiag A (fun z=>Real.sqrt (z-1))
noncomputable def transportAbsInv (A:EndOp E):EndOp E:=spectralDiag A (fun z=>(Real.sqrt (z-1))⁻¹)
noncomputable def transportSupport (A:EndOp E):EndOp E:=spectralDiag A (fun z=>if 0<z-1 then 1 else 0)
noncomputable def transportPolar (A:EndOp E):EndOp E:=A*transportAbsInv A

theorem spectralDiag_star (A:EndOp E) (f:ℝ→ℝ) : star (spectralDiag A f)=spectralDiag A f := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,spectralDiag_inner]

theorem transport_gram_diag (A:EndOp E) : star A*A=spectralDiag A (fun z=>z-1) := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [spectralDiag_repr]
  have h:=gramBasis_diag A x i
  rw [LinearMap.add_apply,one_apply_eq_self,map_add,PiLp.add_apply] at h
  change (gramBasis A).repr (alN A x) i=_
  rw [show ((gramEigenvalues A i+1)-1:ℝ)=gramEigenvalues A i by ring]
  push_cast at h
  linear_combination h

theorem transportAbs_sq (A:EndOp E) : transportAbs A*transportAbs A=star A*A := by
  rw [transportAbs,transport_gram_diag,spectralDiag_mul]
  apply spectralDiag_congr
  intro i
  rw [add_sub_cancel_right,Real.mul_self_sqrt (gramEigenvalues_nonneg A i)]

theorem transportAbsInv_mul (A:EndOp E) : transportAbsInv A*transportAbs A=transportSupport A := by
  rw [transportAbsInv,transportAbs,transportSupport,spectralDiag_mul]
  apply spectralDiag_congr
  intro i
  simp only [add_sub_cancel_right]
  by_cases h:0<gramEigenvalues A i
  · rw [if_pos h,inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne']
  · have hz:gramEigenvalues A i=0:=le_antisymm (le_of_not_gt h) (gramEigenvalues_nonneg A i)
    simp [hz]

theorem transportSupport_sq (A:EndOp E) : transportSupport A*transportSupport A=transportSupport A := by
  rw [transportSupport,spectralDiag_mul]
  apply spectralDiag_congr
  intro i
  split_ifs <;> norm_num

theorem transportPolar_star_mul (A:EndOp E) : star (transportPolar A)*transportPolar A=transportSupport A := by
  unfold transportPolar
  rw [star_mul,show star (transportAbsInv A)=transportAbsInv A from spectralDiag_star A _]
  rw [show transportAbsInv A*star A*(A*transportAbsInv A)=
    transportAbsInv A*(star A*A)*transportAbsInv A by noncomm_ring,transport_gram_diag,transportAbsInv,spectralDiag_mul,spectralDiag_mul,transportSupport]
  apply spectralDiag_congr
  intro i
  simp only [add_sub_cancel_right]
  by_cases h:0<gramEigenvalues A i
  · rw [if_pos h]
    have hs:Real.sqrt (gramEigenvalues A i)≠0:=(Real.sqrt_pos.2 h).ne'
    have hs2:=Real.sq_sqrt h.le
    change (Real.sqrt (gramEigenvalues A i))⁻¹*gramEigenvalues A i*(Real.sqrt (gramEigenvalues A i))⁻¹=1
    calc
      _=(Real.sqrt (gramEigenvalues A i))⁻¹*(Real.sqrt (gramEigenvalues A i))^2*(Real.sqrt (gramEigenvalues A i))⁻¹:=by rw [hs2]
      _=1:=by field_simp
  · have hz:gramEigenvalues A i=0:=le_antisymm (le_of_not_gt h) (gramEigenvalues_nonneg A i)
    simp [hz]

theorem transportSupport_contract (A:EndOp E) (x:E) : ‖transportSupport A x‖≤‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  unfold transportSupport
  rw [←(gramBasis A).repr.norm_map (spectralDiag A _ x),←(gramBasis A).repr.norm_map x,
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [spectralDiag_repr]
  split_ifs <;> simp

theorem transportPolar_contract (A:EndOp E) (x:E) : ‖transportPolar A x‖≤‖x‖ := by
  have h:(Inner.inner ℂ x ((star (transportPolar A)*transportPolar A) x)).re=‖transportPolar A x‖^2:=by
    rw [mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [transportPolar_star_mul] at h
  have hr:‖transportPolar A x‖^2≤‖x‖^2:=by
    rw [←h]
    apply le_trans (Complex.re_le_norm _)
    simpa only [pow_two] using (norm_inner_le_norm x (transportSupport A x)).trans
      (mul_le_mul_of_nonneg_left (transportSupport_contract A x) (norm_nonneg _))
  exact le_of_sq_le_sq hr (norm_nonneg _)

theorem transportPolar_intertwine (A:EndOp E) :
    (A*star A)*transportPolar A=transportPolar A*(star A*A) := by
  unfold transportPolar
  have h:Commute (star A*A) (transportAbsInv A):=by
    rw [transport_gram_diag,transportAbsInv]
    unfold Commute SemiconjBy
    rw [spectralDiag_mul,spectralDiag_mul]
    apply spectralDiag_congr
    intro i
    ring
  calc
    _ = A*((star A*A)*transportAbsInv A):=by noncomm_ring
    _ = _:=by rw [h.eq]; noncomm_ring
end
end YangEvenCuts
