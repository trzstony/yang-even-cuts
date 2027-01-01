import YangEvenCuts.TransportFactorBounds
namespace YangEvenCuts
noncomputable def transportOneStepError (n b:ℕ) (W eps:ℝ):ℝ:=
  (W+1)*20*Real.sqrt eps/particleR n b+
  (2*(W+1)/particleR n b)*eps+
  (1+(W^2+W)/n)/particleR n b

theorem transportOneStepError_nonneg {n b:ℕ} (hb:0<b) (hbn:b<n)
    (W eps:ℝ) (hW:0≤W) (heps:0≤eps):
    0≤transportOneStepError n b W eps:=by
  have hR:0<particleR n b:=(transport_particleR_min hb hbn).1
  unfold transportOneStepError
  positivity

theorem transportOneStepError_bound {n b:ℕ} (hb:0<b) (hbn:b<n)
    (W eps:ℝ) (hW:1≤W) (heps:0≤eps) (heps1:eps≤1)
    (hδ:2*(W+1)/particleR n b≤eps) (hbig:1≤W*Real.sqrt eps) :
    transportOneStepError n b W eps≤47*W*Real.sqrt eps/particleR n b:=by
  let R:=particleR n b
  have hR:0<R:=(transport_particleR_min hb hbn).1
  have hRb:R≤b:=(transport_particleR_min hb hbn).2.1
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hRn:R≤n:=hRb.trans (by exact_mod_cast hbn.le)
  have hW0:0≤W:=by linarith
  have hsq:eps≤Real.sqrt eps:=by
    have h:=Real.sqrt_le_sqrt heps1
    rw [Real.sqrt_one] at h
    nlinarith [Real.sq_sqrt heps,Real.sqrt_nonneg eps]
  have hδ':2*(W+1)≤eps*R:=(div_le_iff₀ hR).mp hδ
  have hWn:W≤eps*n:=by nlinarith only [hδ',mul_le_mul_of_nonneg_left hRn heps,hW]
  have hg:(W^2+W)/(n:ℝ)≤2*W*eps:=by
    apply (div_le_iff₀ hn).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hWn hW0,sq_nonneg (W-1),mul_nonneg (sub_nonneg.mpr hW) hW0]
  unfold transportOneStepError
  change (W+1)*20*Real.sqrt eps/R+2*(W+1)/R*eps+(1+(W^2+W)/n)/R≤_
  have hh:(W+1)*20*Real.sqrt eps+2*(W+1)*eps+(1+(W^2+W)/n)≤47*W*Real.sqrt eps:=by
    nlinarith only [mul_le_mul_of_nonneg_right (show W+1≤2*W by linarith) (Real.sqrt_nonneg eps),
      mul_le_mul_of_nonneg_right (show W+1≤2*W by linarith) heps,
      mul_le_mul_of_nonneg_left hsq hW0,hg,hbig]
  have hdiv:=div_le_div_of_nonneg_right hh hR.le
  convert hdiv using 1 <;> ring
end YangEvenCuts
