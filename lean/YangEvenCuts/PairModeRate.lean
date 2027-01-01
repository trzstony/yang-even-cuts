import YangEvenCuts.PairModeIndex
import YangEvenCuts.PairModeScalar
namespace YangEvenCuts

noncomputable def pairModeErrC:ℝ:=32000*Real.exp 4*44000^2+2

theorem pairMode_error_bound {p q i:ℝ} (hp:2  ≤  p) (hpq:p  ≤  q)
    (hi:Real.exp (-4)*p^(1/1000:ℝ)/160  ≤  i)
    (hi':i  ≤  3*p^(1/1000:ℝ)/20) :
    200*Real.log (p+2)^2/i+i/q+q^(-(1/100:ℝ))  ≤  
      pairModeErrC*p^(-(1/1100:ℝ)) := by
  have hp0:0 < p:=by linarith
  have hq0:0 < q:=by linarith
  have hi0:0 < i:=lt_of_lt_of_le (by positivity) hi
  have hp1:1  ≤  p:=by linarith
  have hlog:=pairMode_log_pow_bound (a:=1/22000) hp (by norm_num) (by norm_num)
  have hlog0:0  ≤  Real.log (p+2):=Real.log_nonneg (by linarith)
  have hlog2:=pow_le_pow_left₀ hlog0 hlog 2
  have hlog2' : Real.log (p+2)^2  ≤  44000^2*p^(1/11000:ℝ):=by
    calc
      _  ≤  ((2/(1/22000:ℝ))*p^(1/22000:ℝ))^2:=hlog2
      _=_:=by
        have hP:(p^(1/22000:ℝ))^(2:ℕ)=p^(1/11000:ℝ):=by rw [pow_two,←Real.rpow_add hp0]; norm_num
        rw [mul_pow,hP]
        norm_num
  have hdiv:200*Real.log (p+2)^2/i  ≤  (32000*Real.exp 4*44000^2)*p^(-(1/1100:ℝ)):=by
    have hexp:Real.exp 4*Real.exp (-4)=1:=by rw [←Real.exp_add]; norm_num
    have hpow:p^(-(1/1100:ℝ))*p^(1/1000:ℝ)=p^(1/11000:ℝ):=by rw [←Real.rpow_add hp0]; norm_num
    apply (div_le_iff₀ hi0).mpr
    calc
      _  ≤  200*(44000^2*p^(1/11000:ℝ)):=by linarith
      _=(32000*Real.exp 4*44000^2*p^(-(1/1100:ℝ)))*(Real.exp (-4)*p^(1/1000:ℝ)/160):=by
        calc
          _ = 200*44000^2*(Real.exp 4*Real.exp (-4))*(p^(-(1/1100:ℝ))*p^(1/1000:ℝ)) := by rw [hexp,hpow]; ring
          _ = _ := by ring
      _  ≤  _:=mul_le_mul_of_nonneg_left hi (by positivity)
  have hratio:i/q  ≤  p^(-(1/1100:ℝ)):=by
    apply (div_le_iff₀ hq0).mpr
    have hpw:p^(1/1000:ℝ)  ≤  p^(1099/1100:ℝ):=Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    have he:p^(-(1/1100:ℝ))*p=p^(1099/1100:ℝ):=by
      calc
        _=p^(-(1/1100:ℝ))*p^(1:ℝ):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hp0]; norm_num
    calc
      _  ≤  3*p^(1/1000:ℝ)/20:=hi'
      _  ≤  p^(1099/1100:ℝ):=by linarith
      _=p^(-(1/1100:ℝ))*p:=he.symm
      _  ≤  _:=mul_le_mul_of_nonneg_left hpq (by positivity)
  have ht:q^(-(1/100:ℝ))  ≤  p^(-(1/1100:ℝ)):=by
    calc
      _  ≤  p^(-(1/100:ℝ)):=Real.rpow_le_rpow_of_nonpos hp0 hpq (by norm_num)
      _  ≤  _:=Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  unfold pairModeErrC
  linarith

end YangEvenCuts
