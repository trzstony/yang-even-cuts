import YangEvenCuts.RigidityWeightedLossScalar
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000

theorem rigidity_need (a h Δ e:ℝ) (ha:0≤a) (ha1:a≤1) (hΔ:0≤Δ) (hsq:a^2+h^2=1)
    (H:1≤a*(1-Δ)+e):h^2/2+a*Δ≤e:=by
  nlinarith [sq_nonneg (1-a)]

theorem rigidity_need_contradiction (a h Δ e:ℝ) (ha:1/2≤a) (hh:0<h) (hΔ:0≤Δ)
    (H:h^2/2+a*Δ≤e) (He:e≤h*Real.sqrt Δ/2):False:=by
  have hs:=Real.sq_sqrt hΔ
  have H1:=mul_le_mul_of_nonneg_right ha hΔ
  have H2:=sq_nonneg (h-Real.sqrt Δ)
  nlinarith only [hs,H,H1,H2,He,mul_nonneg hh.le (Real.sqrt_nonneg Δ),sq_pos_of_pos hh]

theorem rigidity_tail_product (w Δ y z:ℝ) (hw:0<w) (hy:0≤y) (hz:0≤z)
    (H:w*(y^2+z^2)≤18*Δ):
    y*z≤9*Δ/w:=by
  apply (le_div_iff₀ hw).mpr
  have H1:=mul_nonneg hw.le (sq_nonneg (y-z))
  nlinarith only [H,H1]

theorem rigidity_shift_factor (lam C η:ℝ) (hlam:0≤lam) (hC:0≤C) (hη:0≤η)
    (j k l L:ℕ) (hj:0<j) (hk:k≤l+j) (hl:l≤k+j) (hjl:j≤k+l)
    (hmin:min k l≤L) (hL:lam*(L:ℝ)≤η)
    (hξ:C*Real.sqrt (η+2*lam)≤1):
    C*Real.sqrt (lam*((k:ℝ)+j)/(j:ℝ))≤C*Real.sqrt (η+2*lam) ∧
    C*Real.sqrt (lam*((k:ℝ)+j)/(j:ℝ))≤
      max 1 (2*C)*(Real.sqrt (min 1 (lam*(k:ℝ)))+Real.sqrt (min 1 (lam*(l:ℝ)))):=by
  have hkL:k≤L+j:=by omega
  have hjR:1≤(j:ℝ):=by exact_mod_cast hj
  have hkR:(k:ℝ)≤(L:ℝ)+(j:ℝ):=by exact_mod_cast hkL
  have H0:lam*((k:ℝ)+j)/(j:ℝ)≤η+2*lam:=by
    apply (div_le_iff₀ (by positivity)).mpr
    have H1:=mul_le_mul_of_nonneg_left hkR hlam
    have H2:=mul_nonneg hη (sub_nonneg.mpr hjR)
    nlinarith only [H1,H2,hL]
  have H1:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt H0) hC
  refine ⟨H1,?_⟩
  by_cases hsat:1≤lam*(k:ℝ)∨1≤lam*(l:ℝ)
  · have H2:1≤Real.sqrt (min 1 (lam*(k:ℝ)))+Real.sqrt (min 1 (lam*(l:ℝ))) :=by
      rcases hsat with h|h
      · rw [min_eq_left h,Real.sqrt_one]; linarith [Real.sqrt_nonneg (min 1 (lam*(l:ℝ))), Real.sqrt_nonneg (min 1 (lam*(k:ℝ)))]
      · rw [min_eq_left h,Real.sqrt_one]; linarith [Real.sqrt_nonneg (min 1 (lam*(l:ℝ))), Real.sqrt_nonneg (min 1 (lam*(k:ℝ)))]
    exact (H1.trans hξ).trans (by nlinarith [mul_le_mul (le_max_left 1 (2*C)) H2 (by norm_num) (le_trans (by norm_num) (le_max_left 1 (2*C)))])
  · push_neg at hsat
    rw [min_eq_right hsat.1.le,min_eq_right hsat.2.le]
    have hjkl:(j:ℝ)≤(k:ℝ)+l:=by exact_mod_cast hjl
    have H2:lam*((k:ℝ)+j)/(j:ℝ)≤2*(lam*(k:ℝ)+lam*(l:ℝ)):=by
      apply (div_le_iff₀ (by positivity)).mpr
      have H3:=mul_le_mul_of_nonneg_left hjkl hlam
      have H4:=mul_nonneg (show 0≤lam*(k:ℝ)+lam*(l:ℝ) by positivity) (sub_nonneg.mpr hjR)
      nlinarith only [H3,H4,show 0≤lam*(l:ℝ) by positivity]
    have H3:Real.sqrt (lam*((k:ℝ)+j)/(j:ℝ))≤2*(Real.sqrt (lam*(k:ℝ))+Real.sqrt (lam*(l:ℝ))):=by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [Real.sq_sqrt (show 0≤lam*(k:ℝ) by positivity),Real.sq_sqrt (show 0≤lam*(l:ℝ) by positivity),
        mul_nonneg (Real.sqrt_nonneg (lam*(k:ℝ))) (Real.sqrt_nonneg (lam*(l:ℝ)))]
    calc
      _≤C*(2*(Real.sqrt (lam*(k:ℝ))+Real.sqrt (lam*(l:ℝ)))):=mul_le_mul_of_nonneg_left H3 hC
      _=2*C*(Real.sqrt (lam*(k:ℝ))+Real.sqrt (lam*(l:ℝ))):=by ring
      _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end YangEvenCuts
