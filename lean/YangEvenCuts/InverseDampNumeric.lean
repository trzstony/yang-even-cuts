import YangEvenCuts.InverseDegreeMean
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 400000
variable {d:ℕ}

theorem inverseDamp_contract (z:ℝ) (hz:0≤z) (f:Reused.Fk (Fin d)):
    ‖inverseDamp z f‖≤‖f‖:=by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [inverseDamp_norm_sq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro S hS
  have he:Real.exp (-z*(S.card:ℝ))≤1:=by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (one_mul _)

theorem inverseDamp_drop (z:ℝ) (hz:0≤z) (f:Reused.Fk (Fin d)):
    ‖inverseDamp z f‖^2-‖inverseDamp (2*z) f‖^2≤z*inverseDegreeMean (inverseDamp z f):=by
  rw [inverseDamp_norm_sq,inverseDamp_norm_sq,←Finset.sum_sub_distrib,inverseDamp_degree_mean,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  let x:=z*(S.card:ℝ)
  have hx:0≤x:=by unfold x; positivity
  have he:1-Real.exp (-x)≤x:=by linarith [Real.add_one_le_exp (-x)]
  have hn:0≤Real.exp (-x)*‖f S‖^2:=by positivity
  have H:=mul_le_mul_of_nonneg_right he hn
  rw [show -(2*z)*(S.card:ℝ)= -x+ -x by unfold x; ring,Real.exp_add]
  unfold x at H ⊢
  simp only [neg_mul] at H ⊢
  nlinarith only [H]

theorem inverseDamp_initial_drop (z:ℝ) (hz:0≤z) (f:Reused.Fk (Fin d)):
    ‖f‖^2-‖inverseDamp z f‖^2≤z*inverseDegreeMean f:=by
  rw [EuclideanSpace.norm_sq_eq,inverseDamp_norm_sq,←Finset.sum_sub_distrib,inverseDegreeMean,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  have he:1-Real.exp (-z*(S.card:ℝ))≤z*(S.card:ℝ):=by linarith [Real.add_one_le_exp (-z*(S.card:ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (‖f S‖))]

theorem inverseDamp_jensen (z:ℝ) (f:Reused.Fk (Fin d)) (hn:‖f‖=1):
    (‖inverseDamp z f‖^2)^2≤‖inverseDamp (2*z) f‖^2:=by
  have hh:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ:Finset (Finset (Fin d)))
    (fun S=>‖f S‖) (fun S=>Real.exp (-z*(S.card:ℝ))*‖f S‖)
  have he:(∑ S:Finset (Fin d),‖f S‖*(Real.exp (-z*(S.card:ℝ))*‖f S‖))=‖inverseDamp z f‖^2:=by
    rw [inverseDamp_norm_sq]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  have he':(∑ S:Finset (Fin d),(Real.exp (-z*(S.card:ℝ))*‖f S‖)^2)=‖inverseDamp (2*z) f‖^2:=by
    rw [inverseDamp_norm_sq]
    apply Finset.sum_congr rfl
    intro S hS
    rw [mul_pow,←Real.exp_nat_mul]
    push_cast
    congr 2
    ring
  rw [he,he',←EuclideanSpace.norm_sq_eq,hn,one_pow,one_mul] at hh
  exact hh

end YangEvenCuts
