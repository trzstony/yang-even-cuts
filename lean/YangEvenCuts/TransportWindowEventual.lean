import YangEvenCuts.TransportWindowCutoff
namespace YangEvenCuts

theorem transport_window_eventual :
    ∃ N:ℕ,1≤N ∧ ∀ (r:ℕ),N≤r→∀ (R:ℝ),2*(r:ℝ)/3≤R→
      let W:=12*transportK r*Real.sqrt R
      let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
      1≤W ∧ 4*(W+1)≤R ∧ 0≤eps ∧ eps≤1/2 ∧ 2*(W+1)/R≤eps ∧ 1≤W*Real.sqrt eps := by
  obtain ⟨N,hN⟩:=pairCentral_rate_cutoff 2000 (3/8) (1/1200) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M,hM⟩:=pairMode_pow_cutoff (1/1200) 2 (by norm_num) (by norm_num)
  let J:=⌈Real.exp 1⌉₊
  refine ⟨N+M+J+3,by omega,?_⟩
  intro r hr R hR
  dsimp only
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let W:=12*transportK r*Real.sqrt R
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast (show 1≤r by omega)
  have hR0:0<R:=by linarith
  have heps0:0≤eps:=by unfold eps; positivity
  have heps:eps≤1/2:=by
    unfold eps
    rw [Real.rpow_neg hr0.le]
    have hpow:0<(r:ℝ)^(1/1200:ℝ):=by positivity
    exact (inv_anti₀ (show (0:ℝ)<2 by norm_num) (hM r (by omega))).trans_eq (by norm_num)
  obtain ⟨_,hd⟩:=hN r (by omega)
  have hδ:2*(W+1)/R≤eps:=
    (transport_window_delta (show 1≤r by omega) R hR).trans (by linarith only [hd,heps0])
  have hsmall:4*(W+1)≤R:=by
    have hh:2*(W+1)≤eps*R:=(div_le_iff₀ hR0).mp hδ
    nlinarith only [hh,mul_le_mul_of_nonneg_right heps hR0.le]
  have hlog:1≤Real.log r:=by
    have hj:Real.exp 1≤(r:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show J≤r by omega))
    have hh:=Real.log_le_log (Real.exp_pos _) hj
    rwa [Real.log_exp] at hh
  have hK:20≤transportK r:=by
    unfold transportK
    have hs:=Real.sqrt_le_sqrt hlog
    rw [Real.sqrt_one] at hs
    linarith
  have hS:Real.sqrt (r:ℝ)≤2*Real.sqrt R:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr0.le,Real.sq_sqrt hR0.le]
    nlinarith
  have hW:Real.sqrt (r:ℝ)≤W:=by
    unfold W
    nlinarith only [hS,mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg R),Real.sqrt_nonneg R]
  have hW1:1≤W:=(by simpa using Real.sqrt_le_sqrt hr1 : 1≤Real.sqrt r).trans hW
  have hsE:Real.sqrt (r:ℝ)*Real.sqrt eps≥1:=by
    unfold eps
    rw [Real.sqrt_eq_rpow,show Real.sqrt ((r:ℝ)^(-(1/1200:ℝ)))=(r:ℝ)^(-(1/2400:ℝ)) by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hr0.le]; norm_num,←Real.rpow_add hr0]
    exact Real.one_le_rpow hr1 (by norm_num)
  exact ⟨hW1,hsmall,heps0,heps,hδ,hsE.trans (mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg eps))⟩
end YangEvenCuts
