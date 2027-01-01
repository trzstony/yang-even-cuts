import YangEvenCuts.PairCentralSigma
import YangEvenCuts.PairModeIndex
namespace YangEvenCuts

theorem pairCentral_rate_cutoff (C a b:ℝ) (hC:0≤C) (ha:0<b) (hab:b<a) :
    ∃ R:ℕ,∀ r:ℕ,R≤r→0<r ∧ C*(r:ℝ)^(-a)≤(r:ℝ)^(-b)/8 := by
  obtain ⟨R,h⟩:=pairMode_pow_cutoff (a-b) (8*C) (by linarith) (by positivity)
  refine ⟨R+1,?_⟩
  intro r hr
  have hr0:0<r:=by omega
  have hx:0<(r:ℝ):=by positivity
  have hpow:=h r (by omega)
  have hh:=mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le (-a))
  rw [←Real.rpow_add hx,show a-b+ -a = -b by ring] at hh
  exact ⟨hr0,by linarith only [hh]⟩

theorem pairCentral_tail_numeric (A c:ℝ) (hA:1≤A) (hc:0<c) :
    ∃ R:ℕ,∀ r:ℕ,R≤r→
      24*Real.exp (-(c*(r:ℝ)^(1/5:ℝ)))≤(r:ℝ)^(-2*A) := by
  obtain ⟨R,hR⟩:=pairMode_pow_cutoff (1/10) ((24+20*A)/c) (by norm_num) (by positivity)
  refine ⟨R+1,?_⟩
  intro r hr
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast (show 1≤r by omega)
  have h:=hR r (by omega)
  have hpow:1≤(r:ℝ)^(1/10:ℝ):=Real.one_le_rpow hr1 (by norm_num)
  have hh:= (div_le_iff₀ hc).mp h
  have hh':(24+20*A)*(r:ℝ)^(1/10:ℝ)≤c*(r:ℝ)^(1/5:ℝ):=by
    have ht:=mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hr0.le (1/10:ℝ))
    have he:(r:ℝ)^(1/10:ℝ)*(c*(r:ℝ)^(1/10:ℝ))=c*(r:ℝ)^(1/5:ℝ):=by
      rw [show (r:ℝ)^(1/10:ℝ)*(c*(r:ℝ)^(1/10:ℝ))=c*((r:ℝ)^(1/10:ℝ)*(r:ℝ)^(1/10:ℝ)) by ring,←Real.rpow_add hr0]
      norm_num
    rw [mul_assoc,he] at ht
    exact ht
  have hlog:=Real.log_le_rpow_div hr0.le (show 0<(1/10:ℝ) by norm_num)
  have hlog24:Real.log 24≤24:=by linarith [Real.log_le_sub_one_of_pos (show 0<(24:ℝ) by norm_num)]
  have ht:Real.log 24+2*A*Real.log r≤c*(r:ℝ)^(1/5:ℝ):=by
    have h1:=mul_le_mul_of_nonneg_left hlog (show 0≤2*A by linarith)
    nlinarith only [hh',hpow,hlog24,h1]
  rw [←Real.exp_log (by norm_num:0<(24:ℝ)),←Real.exp_add,show (r:ℝ)^(-2*A)=Real.exp (Real.log r*(-2*A)) from Real.rpow_def_of_pos hr0 _]
  apply Real.exp_le_exp.mpr
  linarith only [ht]
end YangEvenCuts
