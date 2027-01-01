import YangEvenCuts.TransportHeatIntegrated
import YangEvenCuts.TransportCovarianceParams
import YangEvenCuts.TransportGridWindowEventual
namespace YangEvenCuts
set_option maxHeartbeats 450000
noncomputable def transportHeatConstant:ℝ:=
  2*(1+2*transportDerivativeCost)*transportGaussianCost^2*
    (36096*(1+transportDerivativeCost)+8*Real.exp transportDerivativeCost*transportDerivativeCost^2+2*transportDerivativeCost)

theorem transportK_lower (r:ℕ) (hr:Real.exp 1≤(r:ℝ)):20≤transportK r:=by
  have h:=Real.log_le_log (Real.exp_pos _) hr
  rw [Real.log_exp] at h
  have hs:=Real.sqrt_le_sqrt h
  rw [Real.sqrt_one] at hs
  unfold transportK
  linarith

theorem transportK_small_power (r:ℕ) (hr:1≤r):
    transportK r≤1100*(r:ℝ)^(1/6000:ℝ):=by
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have h:=Real.log_le_rpow_div hr0.le (show 0<(1/3000:ℝ) by norm_num)
  have hh:Real.log r≤3000*(r:ℝ)^(1/3000:ℝ):=by linarith
  have hsq:=Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (by norm_num : 0≤(3000:ℝ)),Real.sqrt_eq_rpow (x:=(r:ℝ)^(1/3000:ℝ)),
    ←Real.rpow_mul hr0.le] at hsq
  have h3000:Real.sqrt 3000≤55:=by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold transportK
  calc
    _≤20*(Real.sqrt 3000*((r:ℝ)^((1/3000:ℝ)*(1/2)))):=mul_le_mul_of_nonneg_left hsq (by norm_num)
    _≤20*(55*((r:ℝ)^((1/3000:ℝ)*(1/2)))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3000 (by positivity)) (by norm_num)
    _=_:=by norm_num; ring

theorem transport_heat_rate (r:ℕ) (hr:1≤r) (hK:1≤transportK r):
    let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
    let K:=transportK r
    let η:ℝ:=(r:ℝ)^(-(1/4000:ℝ))
    2*(1+2*transportDerivativeCost)*transportGaussianCost^2*
      (36096*K*Real.sqrt eps*(1+transportDerivativeCost)+8*Real.exp transportDerivativeCost*transportDerivativeCost^2*eps+
          2*transportDerivativeCost*Real.exp (-(K^2/4)))≤1100*transportHeatConstant*η:=by
  dsimp only
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let K:=transportK r
  let η:ℝ:=(r:ℝ)^(-(1/4000:ℝ))
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast hr
  have hη:0<η:=Real.rpow_pos_of_pos hr0 _
  have hE:0<eps:=Real.rpow_pos_of_pos hr0 _
  have hE1:eps≤1:=by unfold eps; rw [←Real.rpow_zero (r:ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hmain:K*Real.sqrt eps≤1100*η:=by
    have hK':K≤1100*(r:ℝ)^(1/6000:ℝ):=transportK_small_power r hr
    have hs:Real.sqrt eps=(r:ℝ)^(-(1/2400:ℝ)):=by
      unfold eps
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hr0.le]
      norm_num
    rw [hs]
    calc
      _≤1100*(r:ℝ)^(1/6000:ℝ)*(r:ℝ)^(-(1/2400:ℝ)):=mul_le_mul_of_nonneg_right hK' (by positivity)
      _=1100*η:=by rw [mul_assoc,←Real.rpow_add hr0]; norm_num [η]
  have heη:eps≤η:=Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have htail:Real.exp (-(K^2/4))≤η:=by
    have hlog:0≤Real.log (r:ℝ):=Real.log_nonneg hr1
    have heq:K^2/4=100*Real.log (r:ℝ):=by unfold K transportK; rw [mul_pow,Real.sq_sqrt hlog]; ring
    rw [heq,show -(100*Real.log (r:ℝ))=Real.log (r:ℝ)*(-100) by ring,←Real.rpow_def_of_pos hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hh:η≤1100*η:=by linarith
  have ha:0≤36096*(1+transportDerivativeCost):=by positivity [transportDerivativeCost_pos]
  have hb:0≤8*Real.exp transportDerivativeCost*transportDerivativeCost^2:=by positivity
  have hc:0≤2*transportDerivativeCost:=by positivity [transportDerivativeCost_pos]
  have H:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hmain ha)
    (mul_le_mul_of_nonneg_left (heη.trans hh) hb)) (mul_le_mul_of_nonneg_left (htail.trans hh) hc))
    (show 0≤2*(1+2*transportDerivativeCost)*transportGaussianCost^2 by positivity [transportDerivativeCost_pos])
  unfold transportHeatConstant
  convert H using 1 <;> ring
end YangEvenCuts
