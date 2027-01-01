import YangEvenCuts.InversePreservingOptimizer
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseDamp_drop_quadruple (f:Reused.Fk (Fin d)) (B:ℝ) (hB:0 ≤ B):
    ‖f‖^2-‖inverseDamp (4*B) f‖^2 ≤ 4*(‖f‖^2-‖inverseDamp B f‖^2):=by
  rw [EuclideanSpace.norm_sq_eq,inverseDamp_norm_sq,inverseDamp_norm_sq,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  let a:=Real.exp (-B*(S.card:ℝ))
  have ha:0 ≤ a:=Real.exp_nonneg _
  have ha1:a ≤ 1:=by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (Nat.cast_nonneg _))
  have h1:1-a^4 ≤ 4*(1-a):=by
    have h2:a^2 ≤ 1:=pow_le_one₀ ha ha1
    have h3:a^3 ≤ 1:=pow_le_one₀ ha ha1
    have he:1-a^4=(1-a)*(1+a+a^2+a^3):=by ring
    rw [he]
    have H:1+a+a^2+a^3≤4:=by linarith
    nlinarith only [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr ha1)]
  have he:Real.exp (-(4*B)*(S.card:ℝ))=a^4:=by
    unfold a
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  change ‖f S‖^2-a^4*‖f S‖^2 ≤ 4*(‖f S‖^2-a*‖f S‖^2)
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f S‖)]

theorem inverseDamp_drop_scale (f:Reused.Fk (Fin d)) (B t:ℝ) (hB:0 ≤ B) (ht:t ≤ 4*B):
    ‖f‖^2-‖inverseDamp t f‖^2 ≤ 4*(‖f‖^2-‖inverseDamp B f‖^2):=by
  have h:‖inverseDamp (4*B) f‖^2≤‖inverseDamp t f‖^2:=by
    rw [inverseDamp_norm_sq,inverseDamp_norm_sq]
    apply Finset.sum_le_sum
    intro S hS
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ht (show 0≤(S.card:ℝ) by positivity)])) (sq_nonneg _)
  have H:=inverseDamp_drop_quadruple f B hB
  linarith

end YangEvenCuts
