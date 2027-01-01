import YangEvenCuts.PairModeRate
namespace YangEvenCuts

theorem v3PairMode_numeric_endpoint {r p q i:ℕ} {μ:ℝ}
    (hr:0<r) (hrp:r≤p) (hp:2≤p) (hpq:p≤q) (hμ:0≤μ)
    (hil:Real.exp (-4)*((p:ℝ)^(1/1000:ℝ)/20)/8≤(i:ℝ))
    (hiu:(i:ℝ)≤3*((p:ℝ)^(1/1000:ℝ)/20))
    (hlarge:4*pairModeErrC≤(r:ℝ)^(1/1100:ℝ))
    (hbound:Real.exp (-200*Real.log ((p:ℝ)+2)^2)≤
      wickTau p μ ^ i * Real.exp ((i:ℝ)^2/q)) :
    1-2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ))≤μ := by
  have hc:0<pairModeErrC:=by unfold pairModeErrC; positivity
  have hi0:0<(i:ℝ):=lt_of_lt_of_le (by positivity) hil
  have hqq:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have ht:0<wickTau p μ:=by
    unfold wickTau
    have hh:(1/2:ℝ)≤max (1/2) (max (Real.sqrt μ) μ):=le_max_left _ _
    linarith [Real.rpow_nonneg (show 0≤(p:ℝ) by positivity) (-(1/100:ℝ))]
  have hb:Real.exp (-200*Real.log ((p:ℝ)+2)^2)≤
      (wickTau p μ)^(i:ℝ) * Real.exp ((i:ℝ)^2/q):=by simpa only [Real.rpow_natCast] using hbound
  have hlow:=pairMode_tau_from_correlation hqq hi0 ht hb
  let e:=200*Real.log ((p:ℝ)+2)^2/i+(i:ℝ)/q
  have he0:0≤e:=by unfold e; positivity
  have herr:=pairMode_error_bound (p:=(p:ℝ)) (q:=p) (i:=i) (by exact_mod_cast hp) le_rfl
    (by linarith only [hil]) (by linarith only [hiu])
  have herr':e+(p:ℝ)^(-(1/100:ℝ))≤pairModeErrC*(r:ℝ)^(-(1/1100:ℝ)):=by
    have hratio:(i:ℝ)/q≤(i:ℝ)/p:=div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0<p by omega)) (by exact_mod_cast hpq)
    have hE:e+(p:ℝ)^(-(1/100:ℝ))≤pairModeErrC*(p:ℝ)^(-(1/1100:ℝ)):=by dsimp [e]; linarith only [herr,hratio]
    apply hE.trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hr) (by exact_mod_cast hrp) (by norm_num)) hc.le
  have hsmall:pairModeErrC*(r:ℝ)^(-(1/1100:ℝ))≤1/4:=by
    rw [Real.rpow_neg (by positivity)]
    have hpos:0<(r:ℝ)^(1/1100:ℝ):=by positivity
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ hpos).mpr
    linarith
  have hsmall':e+(p:ℝ)^(-(1/100:ℝ))<1/2:=by linarith
  exact (by linarith only [herr'] : 1-2*pairModeErrC*(r:ℝ)^(-(1/1100:ℝ))≤1-2*(e+(p:ℝ)^(-(1/100:ℝ)))).trans
    (pairMode_mu_from_tau hμ he0 (by exact_mod_cast (show 0<p by omega)) hsmall' hlow)
end YangEvenCuts
