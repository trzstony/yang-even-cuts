import YangEvenCuts.WickInitialNumeric
import YangEvenCuts.WickStableNumeric

namespace YangEvenCuts

theorem wickInitial_class_level {q J j:ℕ} (hq:2≤q) (hJ:1≤J) (hj:j≤J)
    (hlarge:600002≤(q:ℝ)^(1/1000:ℝ)) :
    (q:ℝ)^2≤Real.exp (wickClassLevel q J j) := by
  let x:ℝ:=q
  have hx:1≤x:=by dsimp [x]; exact_mod_cast (show 1≤q by omega)
  have hx0:0<x:=by linarith
  have hlog:Real.log x≤1000*x^(1/1000:ℝ):=by
    have hh:=Real.log_le_rpow_div (show 0≤x by positivity) (show (0:ℝ)<1/1000 by norm_num)
    linarith
  have hp:4000*x^(1/1000:ℝ)≤x^(1/14:ℝ):=by
    calc
      _ ≤ x^(1/1000:ℝ)*x^(1/1000:ℝ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x^(2/1000:ℝ):=by rw [←Real.rpow_add hx0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hJr:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  have hjr:(j:ℝ)≤J:=by exact_mod_cast hj
  have hjb:(j:ℝ)/(2*J)≤1/2:=by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hlevel:x^(1/14:ℝ)/2≤wickClassLevel q J j:=by
    unfold wickClassLevel
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hfinal:2*Real.log x≤wickClassLevel q J j:=by linarith
  calc
    (q:ℝ)^2=Real.exp (2*Real.log x):=by rw [two_mul,Real.exp_add,Real.exp_log hx0,pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr hfinal

theorem wickInitial_qfourth {r s:ℕ} (hr:0<r) (C₀:ℝ) (hC:0<C₀)
    (hs:(s:ℝ)≤C₀*(r:ℝ)^2) :
    ((2*s:ℕ):ℝ)^(1/4:ℝ)≤(2*C₀)^(1/4:ℝ)*Real.sqrt r := by
  have hq:((2*s:ℕ):ℝ)≤(2*C₀)*(r:ℝ)^2:=by push_cast; linarith
  have hh := Real.rpow_le_rpow (by positivity : 0≤((2*s:ℕ):ℝ)) hq (by norm_num : 0≤(1/4:ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast,←Real.rpow_mul (by positivity)] at hh
  norm_num at hh
  rw [Real.sqrt_eq_rpow]
  push_cast
  exact hh

end YangEvenCuts
