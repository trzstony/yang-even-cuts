import YangEvenCuts.MajoranaHomogeneousReturn
import YangEvenCuts.MajoranaRepeatBound

namespace YangEvenCuts
open scoped BigOperators

noncomputable def smallAngleAt (θ:ℝ) (j:ℕ) : ℝ :=
  2*Real.arcsin (Real.sin θ*Real.cos θ^j/Real.sqrt 2)

noncomputable def smallAngleDecay (θ:ℝ) : ℝ := -2*Real.log (Real.cos θ)

theorem smallAngleAt_sin_sq (a:ℝ) (h₀:0≤a) (h₁:a≤1) :
    Real.sin (2*Real.arcsin (a/Real.sqrt 2))^2=a^2*(2-a^2) := by
  let b:=a/Real.sqrt 2
  have hb:b^2=a^2/2:=by unfold b; rw [div_pow,Real.sq_sqrt (by norm_num)]
  have hbn:0≤b:=by unfold b; positivity
  have hbl:b≤1:=by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  change Real.sin (2*Real.arcsin b)^2=_
  rw [Real.sin_two_mul,Real.sin_arcsin (by linarith) hbl,Real.cos_arcsin,mul_pow,mul_pow,
    Real.sq_sqrt (by nlinarith [mul_nonneg hbn (sub_nonneg.mpr hbl)]),hb]
  ring

theorem smallAngleDecay_bounds (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/4) :
    0<smallAngleDecay θ ∧ smallAngleDecay θ≤Real.log 2 := by
  have hc:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hlt:Real.cos θ<1:=by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (by constructor <;> linarith [Real.pi_pos]) (by constructor <;> linarith [Real.pi_pos]) hθ
  have hlow:=Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos]) hθπ
  rw [Real.cos_pi_div_four] at hlow
  have hsq:1/2≤(Real.cos θ)^2:=by
    have he:=pow_le_pow_left₀ (by positivity :0≤Real.sqrt 2/2) hlow 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at he
    norm_num at he
    exact he
  have he:Real.log (1/2)≤Real.log ((Real.cos θ)^2):=Real.log_le_log (by norm_num) hsq
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at he
  norm_num at he
  unfold smallAngleDecay
  exact ⟨by linarith [Real.log_neg hc hlt],by linarith⟩

theorem smallAngleAt_window (q:ℝ) (hq:0≤q) (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/4) (j:ℕ) :
    q*Real.sin θ^2*Real.exp (-(j:ℝ)*smallAngleDecay θ)≤q*Real.sin (smallAngleAt θ j)^2 ∧
    q*Real.sin (smallAngleAt θ j)^2≤2*(q*Real.sin θ^2*Real.exp (-(j:ℝ)*smallAngleDecay θ)) := by
  have hc:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hs:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  let a:=Real.sin θ*Real.cos θ^j
  have ha:0≤a:=mul_nonneg hs.le (pow_nonneg hc.le _)
  have ha1:a≤1:=by
    unfold a
    calc
      _ ≤ Real.sin θ*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le (Real.cos_le_one _)) hs.le
      _ ≤ 1:=by simpa using Real.sin_le_one θ
  have hex:Real.exp (-(j:ℝ)*smallAngleDecay θ)=Real.cos θ^(2*j):=by
    unfold smallAngleDecay
    rw [show -(j:ℝ)*(-2*Real.log (Real.cos θ))=(↑(2*j):ℝ)*Real.log (Real.cos θ) by push_cast; ring,
      ← Real.log_pow,Real.exp_log (pow_pos hc _)]
  have ha2:q*a^2=q*Real.sin θ^2*Real.exp (-(j:ℝ)*smallAngleDecay θ):=by
    rw [hex,pow_mul]
    unfold a
    rw [mul_pow,← pow_mul,Nat.mul_comm j 2]
    ring
  rw [← ha2,smallAngleAt,smallAngleAt_sin_sq a ha ha1]
  have has:a^2≤1:=by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hq (sq_nonneg a)) (sub_nonneg.mpr has)]
  · nlinarith [mul_nonneg hq (sq_nonneg (a^2))]

end YangEvenCuts
