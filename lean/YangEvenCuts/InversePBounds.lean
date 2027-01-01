import YangEvenCuts.InverseOrbit
namespace YangEvenCuts
set_option maxHeartbeats 400000
variable {n:ℕ}

theorem inverseDamp_mono (f:PlaneFock n) (z z':ℝ) (hz:z ≤ z'):
    ‖inverseDamp z' f‖^2≤‖inverseDamp z f‖^2:=by
  rw [inverseDamp_norm_sq,inverseDamp_norm_sq]
  apply Finset.sum_le_sum
  intro S hS
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hz (show 0≤(S.card:ℝ) by positivity)])) (sq_nonneg _)

theorem inverseP_mono (f:PlaneFock n) (z z':ℝ) (hz:z ≤ z'):
    inverseP f z' ≤ inverseP f z:=by
  obtain ⟨x,hx,hmax⟩:=inverseP_attained f z'
  rw [←hmax]
  exact (inverseDamp_mono x z z' hz).trans (inverseP_upper_point f x z hx)

theorem inverseP_bounds (f:PlaneFock n) (hn:‖f‖=1) (z:ℝ) (hz:0 ≤ z):
    0 ≤ inverseP f z ∧ inverseP f z ≤ 1 ∧ 1-inverseP f z ≤ z*inverseDegreeMean f:=by
  obtain ⟨x,hx,hmax⟩:=inverseP_attained f z
  have hxn:‖x‖=1:=(inverseOrbit_norm f x hx).trans hn
  have hupper:inverseP f z ≤ 1:=by
    rw [←hmax,←one_pow 2]
    exact pow_le_pow_left₀ (norm_nonneg _) ((inverseDamp_contract z hz x).trans_eq hxn) 2
  have hd:=inverseDamp_initial_drop z hz f
  rw [hn,one_pow] at hd
  exact ⟨hmax ▸ sq_nonneg _,hupper,by linarith only [hd,inverseP_upper_point f f z (inverseOrbit_start f)]⟩

theorem inverseP_double (f:PlaneFock n) (hn:‖f‖=1) (z:ℝ) (hz:0 ≤ z):
    (inverseP f z)^2 ≤ inverseP f (2*z):=by
  obtain ⟨x,hx,hmax⟩:=inverseP_attained f z
  have hxn:‖x‖=1:=(inverseOrbit_norm f x hx).trans hn
  rw [←hmax]
  exact (inverseDamp_jensen z x hxn).trans (inverseP_upper_point f x (2*z) hx)

theorem inverseP_drop_at_max (f x:PlaneFock n) (z B:ℝ) (hz:0 ≤ z) (hzB:z≤B)
    (hn:‖f‖=1) (hx:x∈inverseOrbit f) (hmax:‖inverseDamp z x‖^2=inverseP f z):
    let D:=inverseP f z-inverseP f (2*z)
    let Δ:=1-inverseP f B
    D ≤ z*inverseDegreeMean (inverseDamp z x) ∧ D ≤ Δ:=by
  dsimp only
  constructor
  · have hh:=inverseP_upper_point f x (2*z) hx
    have hdrop:=inverseDamp_drop z hz x
    rw [hmax] at hdrop
    linarith only [hh,hdrop]
  · have hb:=inverseP_bounds f hn z hz
    have hh:=inverseP_double f hn z hz
    have hm:=inverseP_mono f z B hzB
    nlinarith only [hh,hm,hb.1,hb.2.1,sq_nonneg (1-inverseP f z)]

end YangEvenCuts
