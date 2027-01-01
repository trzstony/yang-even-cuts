import YangEvenCuts.ActualConcentrationScale
import YangEvenCuts.OneBodyParameters

namespace YangEvenCuts

theorem wickInitial_envelope_bound (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    weightedEnvelope r s t/maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)≤
      Real.exp 4*Real.sqrt (3*(r:ℝ)) :=
  (div_le_div_of_nonneg_left (weightedEnvelope_pos _ _ _).le (yang_pos _ _ _) (maxVolume_yang_lower _ _ _)).trans
    (envelope_yang_ratio_bounds r s t hr hrs hst).2

theorem wickInitial_gamma_lower {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    (r:ℝ)/(2*s)≤(oneBodyGamma (slotFraction (r+s+t) r) (slotFraction (r+s+t) t))^2 := by
  let a:ℝ:=r
  let b:ℝ:=s
  let c:ℝ:=t
  have ha:0<a:=by dsimp [a]; exact_mod_cast hr
  have hab:a≤b:=by dsimp [a,b]; exact_mod_cast hrs
  have hbc:b≤c:=by dsimp [b,c]; exact_mod_cast hst
  have hb:0<b:=ha.trans_le hab
  have hc:0<c:=hb.trans_le hbc
  have hn:0<a+b+c:=by positivity
  unfold oneBodyGamma slotFraction
  push_cast
  change a/(2*b)≤(Real.sqrt ((a/(a+b+c))*(1-a/(a+b+c))/((c/(a+b+c))*(1-c/(a+b+c)))))^2
  have hpos:0≤(a/(a+b+c))*(1-a/(a+b+c))/((c/(a+b+c))*(1-c/(a+b+c))):=by
    apply div_nonneg
    · apply mul_nonneg (by positivity)
      rw [sub_nonneg,div_le_one hn]; linarith
    · apply mul_nonneg (by positivity)
      rw [sub_nonneg,div_le_one hn]; linarith
  rw [Real.sq_sqrt hpos]
  have he:(a/(a+b+c))*(1-a/(a+b+c))/((c/(a+b+c))*(1-c/(a+b+c)))=a*(b+c)/(c*(a+b)):=by
    have hh:0<a+b:=by positivity
    have hd:0<1-c/(a+b+c):=by rw [sub_pos,div_lt_one hn]; linarith
    field_simp [hn.ne',hc.ne',hh.ne',hd.ne']
    ring
  rw [he]
  calc
    a/(2*b) ≤ a/(a+b) := div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
    _ = (a*c)/(c*(a+b)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha.le) (by positivity)

noncomputable def wickInitialAlpha (q:ℕ) (c₀:ℝ) : ℝ :=
  c₀*(q:ℝ)^(-(1/4:ℝ))/Real.log ((q:ℝ)+2)

theorem wickInitialAlpha_pos {q:ℕ} (hq:2≤q) {c₀:ℝ} (hc:0<c₀) :
    0<wickInitialAlpha q c₀ := by
  unfold wickInitialAlpha
  have h:(1:ℝ)<(q:ℝ)+2:=by exact_mod_cast (show 1<q+2 by omega)
  exact div_pos (mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<q by omega)) _)) (Real.log_pos h)

end YangEvenCuts
