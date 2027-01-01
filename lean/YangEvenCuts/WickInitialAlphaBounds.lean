import YangEvenCuts.WickInitialScale

namespace YangEvenCuts

theorem wickInitial_log_half {q:ℕ} (hq:2≤q) : (1:ℝ)/2≤Real.log ((q:ℝ)+2) := by
  have hq':(2:ℝ)≤(q:ℝ)+2:=by linarith [show 0≤(q:ℝ) by positivity]
  have he:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  norm_num at he
  exact he.trans (Real.log_le_log (by norm_num) hq')

theorem wickInitialAlpha_le {q:ℕ} (hq:2≤q) {c₀:ℝ} (hc:0≤c₀) :
    wickInitialAlpha q c₀≤2*c₀ := by
  let x:ℝ:=q
  have hx:1≤x:=by dsimp [x]; exact_mod_cast (show 1≤q by omega)
  have hlog:=wickInitial_log_half hq
  have hp:x^(-(1/4:ℝ))≤1:=by
    have hh:=Real.rpow_le_rpow_of_exponent_le hx (show -(1/4:ℝ)≤0 by norm_num)
    rwa [Real.rpow_zero] at hh
  unfold wickInitialAlpha
  apply (div_le_iff₀ (by linarith : 0<Real.log ((q:ℝ)+2))).2
  calc
    c₀*(q:ℝ)^(-(1/4:ℝ)) ≤ c₀*1:=mul_le_mul_of_nonneg_left hp hc
    _ ≤ _ := by nlinarith

theorem wickInitialAlpha_sqrt {q:ℕ} (hq:2≤q) {c₀:ℝ} (hc:0≤c₀) :
    wickInitialAlpha q c₀*Real.sqrt q≤2*c₀*(q:ℝ)^(1/4:ℝ) := by
  let x:ℝ:=q
  have hx:0<x:=by dsimp [x]; exact_mod_cast (show 0<q by omega)
  have hlog:=wickInitial_log_half hq
  have hlog0:0<Real.log (x+2):=by linarith
  unfold wickInitialAlpha
  change c₀*x^(-(1/4:ℝ))/Real.log (x+2)*Real.sqrt x≤2*c₀*x^(1/4:ℝ)
  rw [div_mul_eq_mul_div,mul_assoc,Real.sqrt_eq_rpow,←Real.rpow_add hx]
  have he:-(1/4:ℝ)+(1/2:ℝ)=1/4:=by norm_num
  rw [he]
  apply (div_le_iff₀ hlog0).mpr
  have hh:1≤2*Real.log (x+2):=by linarith
  calc
    _ = (c₀*x^(1/4:ℝ))*1:=by ring
    _ ≤ (c₀*x^(1/4:ℝ))*(2*Real.log (x+2)):=mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end YangEvenCuts
