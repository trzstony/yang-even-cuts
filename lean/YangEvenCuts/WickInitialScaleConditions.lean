import YangEvenCuts.WickInitialAlphaBounds
import YangEvenCuts.WickInitialClassActual

namespace YangEvenCuts

theorem wickInitialAlpha_sqrt_eq {q:ℕ} (hq:0<q) (c₀:ℝ) :
    wickInitialAlpha q c₀*Real.sqrt q=c₀*(q:ℝ)^(1/4:ℝ)/Real.log ((q:ℝ)+2) := by
  have hq':0<(q:ℝ):=by exact_mod_cast hq
  unfold wickInitialAlpha
  rw [div_mul_eq_mul_div,mul_assoc,Real.sqrt_eq_rpow,←Real.rpow_add hq']
  norm_num

theorem wickInitial_log_ratio {r q:ℕ} (hr:0<r) (hq:2≤q) (hrq:2*r≤q) :
    5+Real.log (3*(r:ℝ))/2≤11*Real.log ((q:ℝ)+2) := by
  have hlog:=wickInitial_log_half hq
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hq':2≤(q:ℝ):=by exact_mod_cast hq
  have hrq':2*(r:ℝ)≤q:=by exact_mod_cast hrq
  have hsq:3*(r:ℝ)≤((q:ℝ)+2)^2:=by nlinarith
  have hh:=Real.log_le_log (show 0<3*(r:ℝ) by positivity) hsq
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

theorem particleR_middle_le_q {r s t:ℕ} :
    particleR (r+s+t) s≤(2*s:ℕ) := by
  unfold particleR
  push_cast
  have hh:0≤(s:ℝ)/((r:ℝ)+s+t):=by positivity
  have hmul:=mul_nonneg (show 0≤(s:ℝ) by positivity) hh
  nlinarith

noncomputable def wickInitialC₀ (C₀:ℝ) : ℝ := max 1 ((2*C₀)^(1/4:ℝ))

noncomputable def wickInitialc₀ (C₀:ℝ) : ℝ :=
  min (min (1/2) (orderedRadius/4))
    (min (1/(44*10016*concentrationConstant*wickInitialC₀ C₀)) (1/(8*wickInitialC₀ C₀)))

theorem wickInitialC₀_ge_one (C₀:ℝ) : 1≤wickInitialC₀ C₀:=le_max_left _ _

theorem wickInitialc₀_pos (C₀:ℝ) : 0<wickInitialc₀ C₀ := by
  have hm:0<wickInitialC₀ C₀:=(zero_lt_one).trans_le (wickInitialC₀_ge_one C₀)
  unfold wickInitialc₀
  exact lt_min
    (lt_min (by norm_num) (div_pos orderedRadius_pos (by norm_num)))
    (lt_min (by have := concentrationConstant_pos; positivity) (by positivity))

theorem wickInitialc₀_caps (C₀:ℝ) :
    wickInitialc₀ C₀≤1/2 ∧ wickInitialc₀ C₀≤orderedRadius/4 ∧
    wickInitialc₀ C₀≤1/(44*10016*concentrationConstant*wickInitialC₀ C₀) ∧
    wickInitialc₀ C₀≤1/(8*wickInitialC₀ C₀) := by
  unfold wickInitialc₀
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

theorem wickInitialAlpha_sigma_bound {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (C₀:ℝ) (hC:0<C₀) (hs:(s:ℝ)≤C₀*(r:ℝ)^2) (c₀:ℝ) (hc:0≤c₀) :
    let R:=particleR (r+s+t) s
    let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) R (particleR (r+s+t) t)
    wickInitialAlpha (2*s) c₀*Real.sqrt R*concentrationSigma r K≤11*c₀*wickInitialC₀ C₀ := by
  dsimp only
  let q:ℕ:=2*s
  let R:=particleR (r+s+t) s
  let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) R (particleR (r+s+t) t)
  let α:=wickInitialAlpha q c₀
  let L:=Real.log ((q:ℝ)+2)
  let M:=wickInitialC₀ C₀
  have hq:2≤q:=by dsimp [q]; omega
  have hq0:0<q:=by omega
  have hL:0<L:=by dsimp [L]; linarith [wickInitial_log_half hq]
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hsr:0<Real.sqrt (r:ℝ):=Real.sqrt_pos.2 hr'
  have ha:0≤α:=by unfold α wickInitialAlpha; positivity
  have hσ:0≤concentrationSigma r K:=by
    unfold concentrationSigma
    exact div_nonneg (by linarith [Real.log_nonneg (show 1≤K from actual_K_ge_one)]) (Real.sqrt_nonneg _)
  have hR:Real.sqrt R≤Real.sqrt (q:ℝ):=Real.sqrt_le_sqrt particleR_middle_le_q
  have hfourth:((q:ℝ))^(1/4:ℝ)≤M*Real.sqrt r:=
    (wickInitial_qfourth hr C₀ hC hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hlog:5+Real.log (3*(r:ℝ))/2≤11*L:=wickInitial_log_ratio hr hq (by dsimp [q]; omega)
  change α*Real.sqrt R*concentrationSigma r K≤11*c₀*M
  calc
    _ ≤ α*Real.sqrt (q:ℝ)*concentrationSigma r K:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR ha) hσ
    _ ≤ α*Real.sqrt (q:ℝ)*((5+Real.log (3*(r:ℝ))/2)/Real.sqrt r):=
      mul_le_mul_of_nonneg_left (actual_concentrationSigma_bound r s t hr hrs hst) (by positivity)
    _ = (c₀*(q:ℝ)^(1/4:ℝ)/L)*((5+Real.log (3*(r:ℝ))/2)/Real.sqrt r):=by
      rw [wickInitialAlpha_sqrt_eq hq0]
    _ ≤ (c₀*(M*Real.sqrt r)/L)*((11*L)/Real.sqrt r):=by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfourth hc) hL.le
      · exact div_le_div_of_nonneg_right hlog hsr.le
      · exact hσ.trans (actual_concentrationSigma_bound r s t hr hrs hst)
      · have hM:0≤M:=zero_le_one.trans (wickInitialC₀_ge_one C₀)
        positivity
    _ = _ := by field_simp [hL.ne',hsr.ne']

end YangEvenCuts
