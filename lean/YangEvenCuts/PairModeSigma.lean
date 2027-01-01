import YangEvenCuts.ActualConcentrationScale
namespace YangEvenCuts

theorem pairMode_sigma_rate (r s t:ℕ) (hr:0 < r) (hrs:r  ≤  s) (hst:s  ≤  t) :
    concentrationSigma r (transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t))  ≤ 
      11*(r:ℝ)^(-(1/1100:ℝ)) := by
  have hr0:0 < (r:ℝ):=by positivity
  have hr1:1  ≤  (r:ℝ):=by exact_mod_cast (show 1 ≤ r by omega)
  have h:=Real.log_le_rpow_div (show 0 ≤ 3*(r:ℝ) by positivity) (show (0:ℝ) < 1/4 by norm_num)
  have h3:(3:ℝ)^(1/4:ℝ) ≤ 3:=by
    have hh:=Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 3 by norm_num) (show (1/4:ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at hh
  have hlog:Real.log (3*(r:ℝ)) ≤ 12*(r:ℝ)^(1/4:ℝ):=by
    rw [Real.mul_rpow (by norm_num) hr0.le] at h
    have hh:=mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hr0.le (1/4:ℝ))
    linarith
  have hpow:1 ≤ (r:ℝ)^(1/4:ℝ):=Real.one_le_rpow hr1 (by norm_num)
  have hnum:5+Real.log (3*(r:ℝ))/2 ≤ 11*(r:ℝ)^(1/4:ℝ):=by linarith
  refine (actual_concentrationSigma_bound r s t hr hrs hst).trans ?_
  calc
    _  ≤  11*(r:ℝ)^(1/4:ℝ)/Real.sqrt r:=div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _=11*(r:ℝ)^(-(1/4:ℝ)):=by
      rw [Real.sqrt_eq_rpow,Real.rpow_neg hr0.le,div_eq_mul_inv,mul_assoc,←Real.rpow_neg hr0.le,←Real.rpow_add hr0]
      norm_num
      exact Real.rpow_neg hr0.le _
    _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by norm_num)
end YangEvenCuts
