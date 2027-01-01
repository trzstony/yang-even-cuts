import YangEvenCuts.WickBaseScale
import YangEvenCuts.PrimitiveNormalized

namespace YangEvenCuts

theorem pairMode_tau_from_correlation {p q idx tau:ℝ} (hq:0<q) (hi : 0 < idx) (hTau:0<tau)
    (h:Real.exp (-200*Real.log (p+2)^2)≤tau^idx*Real.exp (idx^2/q)) :
    1-(200*Real.log (p+2)^2/idx+idx/q)≤tau := by
  have hp:0<tau^idx:=Real.rpow_pos_of_pos hTau _
  have hh:=Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_rpow hTau,Real.log_exp] at hh
  have hlog:=Real.log_le_sub_one_of_pos hTau
  have H:-(200*Real.log (p+2)^2/idx+idx/q)≤Real.log tau:=by
    apply le_of_mul_le_mul_right _ hi
    calc
      _ = -200*Real.log (p+2)^2-idx^2/q:=by field_simp; ring
      _ ≤ _:=by linarith only [hh]
  linarith

theorem pairMode_mu_from_tau {q μ e:ℝ} (hμ:0≤μ) (he:0≤e) (hq:0<q)
    (hsmall:e+q^(-(1/100:ℝ))<1/2) (ht:1-e≤wickTau q μ) :
    1-2*(e+q^(-(1/100:ℝ)))≤μ:=by
  by_cases h1:1≤μ
  · linarith [Real.rpow_nonneg hq.le (-(1/100:ℝ))]
  have hs:Real.sqrt μ≤1:=Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hμs:μ≤Real.sqrt μ:=by
    nlinarith [Real.sq_sqrt hμ,Real.sqrt_nonneg μ,mul_nonneg (Real.sqrt_nonneg μ) (sub_nonneg.mpr hs)]
  unfold wickTau at ht
  rw [max_eq_left hμs] at ht
  have hgt:1/2<Real.sqrt μ:=by
    by_contra hn
    rw [max_eq_left (le_of_not_gt hn)] at ht
    linarith
  rw [max_eq_right hgt.le] at ht
  have hs2:=Real.sq_sqrt hμ
  nlinarith [sq_nonneg (1-Real.sqrt μ)]

end YangEvenCuts
