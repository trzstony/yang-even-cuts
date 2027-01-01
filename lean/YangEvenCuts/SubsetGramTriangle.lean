import YangEvenCuts.SubsetGramCloseness
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 400000
variable {n:ℕ}

theorem subsetHSsq_add (A B:Matrix (Fin (2*n)) (Fin (2*n)) ℂ):
    wickHSsq (A+B)≤2*(wickHSsq A+wickHSsq B):=by
  unfold wickHSsq
  rw [mul_add]
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  change ‖A i j+B i j‖^2≤2*‖A i j‖^2+2*‖B i j‖^2
  have h:=norm_add_le (A i j) (B i j)
  have hs:‖A i j+B i j‖^2≤(‖A i j‖+‖B i j‖)^2:=by gcongr
  nlinarith only [hs,sq_nonneg (‖A i j‖-‖B i j‖)]

theorem subsetHSsq_triangle (A B C:Matrix (Fin (2*n)) (Fin (2*n)) ℂ):
    wickHSsq (A-C)≤2*(wickHSsq (A-B)+wickHSsq (B-C)):=by
  rw [show A-C=(A-B)+(B-C) by abel]
  exact subsetHSsq_add _ _

end YangEvenCuts
