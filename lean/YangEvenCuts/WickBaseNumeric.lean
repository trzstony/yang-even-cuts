import YangEvenCuts.WickTestRMSScale

namespace YangEvenCuts

theorem wickBase_pair_square (q S μ D:ℝ) (hq:1≤q) (hS₁:q/4≤S) (hS₂:S≤q/2)
    (hμ:0≤μ) (hμ₂:μ≤2) (hD:0≤D) (hDq:D≤q^(1/3:ℝ)/100) :
    (Real.sqrt (S*μ)+D)^2≤S*(μ+q^(-(1/6:ℝ))) := by
  have hq0:0<q:=by linarith
  have hS:0≤S:=by linarith
  have hμS:0≤S*μ:=by positivity
  have hμq:S*μ≤q:=by nlinarith [mul_le_mul_of_nonneg_left hμ₂ hS]
  have hc:Real.sqrt (S*μ)≤Real.sqrt q:=Real.sqrt_le_sqrt hμq
  have hsum:2*Real.sqrt (S*μ)*D+D^2≤q^(5/6:ℝ)/4:=by
    have hl:2*Real.sqrt (S*μ)*D≤2*Real.sqrt q*(q^(1/3:ℝ)/100):=by gcongr
    have he:2*Real.sqrt q*(q^(1/3:ℝ)/100)=q^(5/6:ℝ)/50:=by
      rw [Real.sqrt_eq_rpow]
      have hh:=Real.rpow_add hq0 (1/2) (1/3)
      have h:(1/2:ℝ)+1/3=5/6:=by norm_num
      rw [h] at hh
      rw [hh]
      ring
    have hD2:=pow_le_pow_left₀ hD hDq 2
    have hh:(q^(1/3:ℝ)/100)^2=q^(2/3:ℝ)/10000:=by
      rw [div_pow,←Real.rpow_natCast,←Real.rpow_mul hq0.le]
      norm_num
    rw [he] at hl
    rw [hh] at hD2
    have hp:q^(2/3:ℝ)≤q^(5/6:ℝ):=Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    nlinarith [Real.rpow_nonneg hq0.le (5/6:ℝ)]
  have hS' : q^(5/6:ℝ)/4≤S*q^(-(1/6:ℝ)):=by
    have he:q^(5/6:ℝ)/4=(q/4)*q^(-(1/6:ℝ)):=by
      rw [show (5/6:ℝ)=1+(-(1/6:ℝ)) by norm_num,Real.rpow_add hq0,Real.rpow_one]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hS₁ (by positivity)
  rw [add_sq,Real.sq_sqrt hμS,mul_add]
  have hh:=hsum.trans hS'
  linarith

end YangEvenCuts
