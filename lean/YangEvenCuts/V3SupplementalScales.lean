import YangEvenCuts.WickInverseNumeric
import YangEvenCuts.PrimitiveLocalizationNumeric
import YangEvenCuts.WickInitialScaleConditions
namespace YangEvenCuts
open scoped BigOperators

/-- The new explicit tail-window check is independent of the large degree q. -/
theorem v3_primitive_window_scale (p q L i k:ℝ)
    (hp:216≤ p) (hpq:p≤ q) (_hL:0≤ L) (hLp:L≤ p^(1/3:ℝ))
    (hi:0≤ i) (hiL:i≤3*L) (hk:k≤2*i):
    k≤6*L ∧ 6*L≤ q/2 ∧ 8*i^2/q≤72*p^(-(1/3:ℝ)) := by
  have hp0:0<p:=by linarith
  have hp1:1≤ p:=by linarith
  have hq0:0<q:=by linarith
  have hp13:12≤ p^(2/3:ℝ):=by
    have hh:=Real.rpow_le_rpow (show (0:ℝ)≤216 by norm_num) hp (show (0:ℝ)≤2/3 by norm_num)
    have he:(216:ℝ)^(2/3:ℝ)=36:=by
      rw [show (216:ℝ)=6^3 by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤6)]
      norm_num
    rw [he] at hh
    linarith
  have hh:12*p^(1/3:ℝ)≤ p:=by
    calc
      _≤ p^(2/3:ℝ)*p^(1/3:ℝ):=mul_le_mul_of_nonneg_right hp13 (by positivity)
      _=_:=by rw [←Real.rpow_add hp0]; norm_num
  refine ⟨by linarith,by linarith,?_⟩
  apply (div_le_iff₀ hq0).mpr
  have hi2:i^2≤(3*p^(1/3:ℝ))^2:=pow_le_pow_left₀ hi (by linarith) 2
  have he:(3*p^(1/3:ℝ))^2=9*p^(2/3:ℝ):=by
    have he2:(p^(1/3:ℝ))^2=p^(2/3:ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_mul hp0.le]; norm_num
    rw [mul_pow,he2]
    norm_num
  rw [he] at hi2
  have hh1:p^(2/3:ℝ)=p^(-(1/3:ℝ))*p:=by
    calc
      _=p^(-(1/3:ℝ))*p^(1:ℝ):=by rw [←Real.rpow_add hp0]; norm_num
      _=_:=by rw [Real.rpow_one]
  rw [hh1] at hi2
  nlinarith only [hi2,mul_le_mul_of_nonneg_left hpq (show 0≤ p^(-(1/3:ℝ)) by positivity)]

/-- Explicit norm of the positive-loss terms in the inverse rule on degree k,2.
It strengthens the bound by one used in the uniform induction. -/
theorem v3_inverse_loss_scale (B q:ℝ) {J k:ℕ} (hq:0<q) (hB:q/4≤B)
    (hJ:1≤J) (hk:2≤ k) (hkJ:k≤2*J) (he:Even k):
    (8*(J:ℝ))*wickT B J (k-1)*wickT B J 1+
      (8*(J:ℝ))^2*wickT B J (k-2)≤
      wickT B J k*(272*(J:ℝ)^3*Real.sqrt ((J:ℝ)/q)) := by
  have hB0:0<B:=by linarith
  have hT:0<wickT B J k:=wickT_pos hB0 hJ k
  have hJ1:1≤(J:ℝ):=by exact_mod_cast hJ
  have h1:=wickDrop_one_even hB0 hJ (a:=k) (by omega) hkJ he
  have h2:=wickDrop_two_bound hB0 hJ hk hkJ
  unfold wickDrop at h1 h2
  have h1':wickT B J (k-1)≤3*(J:ℝ)*Real.sqrt ((J:ℝ)/B)*wickT B J k:=(div_le_iff₀ hT).mp h1
  have h2':wickT B J (k-2)≤Real.sqrt ((J:ℝ)/B)*wickT B J k:=(div_le_iff₀ hT).mp h2
  have hroot:Real.sqrt ((J:ℝ)/B)≤2*Real.sqrt ((J:ℝ)/q):=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have H:(0:ℝ)<q/4:=by linarith
    calc
      _≤(J:ℝ)/(q/4):=div_le_div_of_nonneg_left (by positivity) H hB
      _=_:=by ring
  rw [wickT_one]
  calc
    _≤(8*(J:ℝ))*(3*(J:ℝ)*Real.sqrt ((J:ℝ)/B)*wickT B J k)*(3*(J:ℝ))+
      (8*(J:ℝ))^2*(Real.sqrt ((J:ℝ)/B)*wickT B J k):=by gcongr
    _=wickT B J k*((72*(J:ℝ)^3+64*(J:ℝ)^2)*Real.sqrt ((J:ℝ)/B)):=by ring
    _≤wickT B J k*(136*(J:ℝ)^3*(2*Real.sqrt ((J:ℝ)/q))):=by
      apply mul_le_mul_of_nonneg_left _ hT.le
      apply mul_le_mul _ hroot (by positivity) (by positivity)
      nlinarith [mul_nonneg (sq_nonneg (J:ℝ)) (show 0≤(J:ℝ)-1 by linarith)]
    _=_:=by ring

end YangEvenCuts
