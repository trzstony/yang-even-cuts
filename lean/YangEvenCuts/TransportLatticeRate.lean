import YangEvenCuts.TransportHeatScale
namespace YangEvenCuts
set_option maxHeartbeats 400000

noncomputable def transportLocalConstant:ℝ:=55*1100^3*Real.exp 1

theorem transport_local_rate (r:ℕ) (hr:1≤r):
    55*transportK r^3/Real.sqrt r≤55*1100^3*(r:ℝ)^(-(499/1000:ℝ)):=by
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast hr
  have hK:=transportK_small_power r hr
  have hK0:0≤transportK r:=by unfold transportK; positivity
  have hh:=pow_le_pow_left₀ hK0 hK 3
  rw [mul_pow,←Real.rpow_mul_natCast hr0.le] at hh
  have h:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (show 0≤(55:ℝ) by norm_num)) (Real.sqrt_nonneg r)
  rw [Real.sqrt_eq_rpow] at h ⊢
  apply h.trans
  norm_num only [Nat.cast_ofNat] at *
  rw [←mul_assoc, mul_div_assoc,←Real.rpow_sub hr0]
  norm_num only [show (55:ℝ)*1331000000=73205000000 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)

theorem transport_local_relative_eventual:
    ∃ N:ℕ,1≤N ∧ ∀ r:ℕ,N≤r→
      let B:=55*transportK r^3/Real.sqrt r
      B*Real.exp B≤1/2 ∧ B*Real.exp B≤transportLocalConstant*(r:ℝ)^(-(1/4:ℝ)):=by
  obtain ⟨N,hN⟩:=pairCentral_rate_cutoff transportLocalConstant (499/1000) (1/4)
    (by unfold transportLocalConstant; positivity) (by norm_num) (by norm_num)
  refine ⟨N+1,by omega,?_⟩
  intro r hr
  dsimp only
  let B:=55*transportK r^3/Real.sqrt r
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast (show 1≤r by omega)
  have hB:0≤B:=by unfold B transportK; positivity
  have hh:=transport_local_rate r (by omega)
  have hC:= (hN r (by omega)).2
  have hrpow:(r:ℝ)^(-(1/4:ℝ))≤1:=by rw [←Real.rpow_zero (r:ℝ)]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hE:1≤Real.exp 1:=by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hB1:B≤1:=by
    have h:=mul_le_mul_of_nonneg_left hE hB
    have h':B*Real.exp 1≤transportLocalConstant*(r:ℝ)^(-(499/1000:ℝ)):=by
      unfold transportLocalConstant
      convert mul_le_mul_of_nonneg_right hh (Real.exp_nonneg 1) using 1 <;> ring
    linarith only [h,h',hC,hrpow]
  have H:B*Real.exp B≤transportLocalConstant*(r:ℝ)^(-(499/1000:ℝ)):=by
    unfold transportLocalConstant
    convert mul_le_mul hh (Real.exp_le_exp.mpr hB1) (Real.exp_nonneg _) (by positivity) using 1 <;> ring
  exact ⟨by linarith only [H,hC,hrpow],H.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by unfold transportLocalConstant; positivity))⟩

theorem transport_lattice_tail_rate (r:ℕ) (hr:1≤r) (h R:ℝ) (hh:0<h) (hR:0<R) (hRh:h/2≤R)
    (u:ℝ) (hu:u=transportK r*Real.sqrt R) (hu2:2≤u):
    Real.exp (-u^2/(3*h))≤(r:ℝ)^(-(2:ℝ)) ∧
    Real.exp (-(u-1)^2/(2*R))≤(r:ℝ)^(-(2:ℝ)):=by
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hr1:1≤(r:ℝ):=by exact_mod_cast hr
  have hlog:=Real.log_nonneg hr1
  have hsq:u^2=400*Real.log r*R:=by rw [hu,mul_pow,transportK,mul_pow,Real.sq_sqrt hlog,Real.sq_sqrt hR.le]; ring
  have hmain:u^2/(3*h)≥2*Real.log r:=by
    apply (le_div_iff₀ (by positivity:0<3*h)).2
    rw [hsq]
    nlinarith only [mul_le_mul_of_nonneg_left hRh hlog, mul_nonneg hlog hh.le]
  have hsq':u^2/4≤(u-1)^2:=by nlinarith [sq_nonneg (u-2),mul_nonneg (sub_nonneg.mpr hu2) (show 0≤u by linarith)]
  have hmain':(u-1)^2/(2*R)≥2*Real.log r:=by
    apply (le_div_iff₀ (by positivity:0<2*R)).2
    rw [hsq] at hsq'
    nlinarith only [hsq',mul_nonneg hlog hR.le]
  rw [Real.rpow_def_of_pos hr0]
  simp only [neg_div]; exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩
end YangEvenCuts
