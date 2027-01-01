import YangEvenCuts.V3InitialAlpha
import YangEvenCuts.WickTestRMSScale

namespace YangEvenCuts

theorem v3Initial_rms_eventual (c:ℝ) (hc:0<c) :
    ∃ P:ℕ,∀ p q:ℕ,P≤p→2≤p→p≤q→
    4*(p:ℝ)^(1/14:ℝ)/v3InitialAlpha p q c≤v3BaseError p q/100 := by
  obtain ⟨P,hP⟩:=wickInitial_rms_eventual c 100 hc (by norm_num)
  refine ⟨P,?_⟩
  intro p q hp hp2 hpq
  have hp0:0<(p:ℝ):=by positivity
  have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hα:0<v3InitialAlpha p q c:=v3InitialAlpha_pos hp2 hpq hc
  have ha:0<wickInitialAlpha p c:=wickInitialAlpha_pos hp2 hc
  have hL:0<Real.log ((p:ℝ)+2):=by linarith [wickInitial_log_half hp2]
  have hratio:wickInitialAlpha p c/v3InitialAlpha p q c=Real.sqrt (q:ℝ)*(p:ℝ)^(-(3/4:ℝ)):=by
    apply (div_eq_iff hα.ne').mpr
    rw [mul_comm,←mul_assoc]
    rw [v3InitialAlpha_sqrt (by omega) hpq]
    unfold wickInitialAlpha
    rw [div_mul_eq_mul_div, mul_assoc,Real.sqrt_eq_rpow,←Real.rpow_add hp0]
    norm_num
  calc
    _=(4*(p:ℝ)^(1/14:ℝ)/wickInitialAlpha p c)*(wickInitialAlpha p c/v3InitialAlpha p q c):=by field_simp
    _≤((p:ℝ)^(1/3:ℝ)/100)*(wickInitialAlpha p c/v3InitialAlpha p q c):=
      mul_le_mul_of_nonneg_right (hP p hp) (by positivity)
    _=Real.sqrt q*(p:ℝ)^(-(5/12:ℝ))/100:=by
      rw [hratio]
      rw [div_mul_eq_mul_div,mul_left_comm,←Real.rpow_add hp0]
      norm_num
    _≤_:=by
      unfold v3BaseError
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤p by omega)) (by norm_num)

end YangEvenCuts
