import YangEvenCuts.InverseWindowEndpoint
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

/-- Explicit log-loss removal in Eq. invangle, for every positive rate η≤1. -/
theorem inverse_deficit_rate (r η C K Δ m U:ℝ)
    (hr:1≤r) (hη:0<η) (hη1:η≤1) (hC:0≤C) (hK:0≤K)
    (hΔ:0≤Δ) (hm:0≤m) (hmr:m≤C*r) (hU:1-U≤K*r^(-η))
    (hangle:0<Δ→Δ/(2^32*(1+Real.log (2+m/Δ))^3)≤1-U):
    Δ ≤ max 1 (2^32*K*(1+Real.log (2+C)+12/η)^3)*r^(-η/2):=by
  have hr0:0<r:=by linarith
  have hp:0<r^(-η/2):=Real.rpow_pos_of_pos hr0 _
  by_cases he:Δ≤r^(-η/2)
  · exact he.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) _) hp.le)
  have hΔ0:0<Δ:=hp.trans (lt_of_not_ge he)
  have hdiv:m/Δ≤C*r^(1+η/2):=by
    calc
      _≤m/r^(-η/2):=div_le_div_of_nonneg_left hm hp (le_of_lt (lt_of_not_ge he))
      _≤C*r/r^(-η/2):=div_le_div_of_nonneg_right hmr hp.le
      _=_:=by
        rw [mul_div_assoc]
        congr 1
        calc
          r/r^(-η/2)=r^(1:ℝ)/r^(-η/2):=by rw [Real.rpow_one]
          _=_:=by rw [←Real.rpow_sub hr0]; congr 1; ring
  have hpow:r^(1+η/2)≤r^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hbound:2+m/Δ≤(2+C)*r^(2:ℝ):=by
    have h2:1≤r^(2:ℝ):=Real.one_le_rpow hr (by norm_num)
    nlinarith only [hdiv,mul_le_mul_of_nonneg_left hpow hC,h2]
  have hlog:=Real.log_le_log (by positivity:0<2+m/Δ) hbound
  rw [Real.log_mul (by positivity:2+C≠0) (Real.rpow_pos_of_pos hr0 _).ne',Real.log_rpow hr0] at hlog
  have hlogr:=Real.log_le_rpow_div hr0.le (show 0<η/6 by positivity)
  let Q:=1+Real.log (2+C)+12/η
  have hQbase:0≤1+Real.log (2+C):=by
    have h:=Real.log_nonneg (show 1≤2+C by linarith)
    linarith
  have hQ:0≤Q:=by dsimp [Q]; positivity
  have hpow1:1≤r^(η/6):=Real.one_le_rpow hr (by positivity)
  have hL:1+Real.log (2+m/Δ)≤Q*r^(η/6):=by
    have h1:=mul_le_mul_of_nonneg_left hpow1 hQbase
    have h2:2*(r^(η/6)/(η/6))=(12/η)*r^(η/6):=by ring
    dsimp only [Q]
    nlinarith only [hlog,hlogr,h1,h2]
  have hL0:0<1+Real.log (2+m/Δ):=by
    have h:=Real.log_nonneg (show 1≤2+m/Δ by have := div_nonneg hm hΔ0.le; linarith)
    linarith
  have H:Δ≤(1-U)*(2^32*(1+Real.log (2+m/Δ))^3):=(div_le_iff₀ (by positivity)).1 (hangle hΔ0)
  have hU0:0≤1-U:=by
    have hh:=hangle hΔ0
    exact (by positivity : 0≤Δ/(2^32*(1+Real.log (2+m/Δ))^3)).trans hh
  have hh:Δ≤2^32*K*Q^3*r^(-η/2):=by
    calc
      _≤(1-U)*(2^32*(Q*r^(η/6))^3):=H.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hL 3) (by positivity)) hU0)
      _≤(K*r^(-η))*(2^32*(Q*r^(η/6))^3):=mul_le_mul_of_nonneg_right hU (by positivity)
      _=_:=by
        have hx:(r^(η/6))^3=r^(η/2):=by
          rw [←Real.rpow_natCast,←Real.rpow_mul hr0.le]
          congr 1; push_cast; ring
        rw [mul_pow,hx]
        calc
          _=2^32*K*Q^3*(r^(-η)*r^(η/2)):=by ring
          _=_:=by rw [←Real.rpow_add hr0]; congr 1; ring
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)

end YangEvenCuts
