import YangEvenCuts.PrimitiveLocalizationEventually
import YangEvenCuts.WickStableNumeric
import YangEvenCuts.WickInitialScaleConditions
namespace YangEvenCuts

theorem pairMode_log_pow_bound {p a:ℝ} (hp:2≤p) (ha:0<a) (ha':a≤1) :
    Real.log (p+2)≤(2/a)*p^a := by
  have h:=Real.log_le_rpow_div (show 0≤p+2 by linarith) ha
  have hpow:(p+2)^a≤2*p^a:=by
    calc
      _≤(2*p)^a:=Real.rpow_le_rpow (by linarith) (by linarith) ha.le
      _=2^a*p^a:=Real.mul_rpow (by norm_num) (by linarith)
      _≤_:=mul_le_mul_of_nonneg_right
        (by have hh:=Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) ha'; rwa [Real.rpow_one] at hh)
        (by positivity)
  exact h.trans (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hpow ha.le)

theorem pairMode_pow_cutoff (a C:ℝ) (ha:0<a) (hC:0≤C) :
    ∃ R:ℕ,∀ r:ℕ,R≤r→C≤(r:ℝ)^a := by
  refine ⟨⌈C^(1/a)⌉₊+1,?_⟩
  intro r hr
  have h: C^(1/a)≤(r:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hh:=Real.rpow_le_rpow (Real.rpow_nonneg hC _) h ha.le
  rw [←Real.rpow_mul hC,show 1/a*a=1 by field_simp,Real.rpow_one] at hh
  exact hh

theorem pairMode_index_window : ∃ R:ℕ,∀ p q:ℕ,R≤p→p≤q→
    let L:ℝ:=(p:ℝ)^(1/1000:ℝ)/20
    Real.log ((p:ℝ)+2)^3≤L ∧ L≤(p:ℝ)^(1/3:ℝ) ∧
    0<L ∧ 3*L≤(wickJ q:ℝ) ∧ 6*L≤(q:ℝ) := by
  obtain ⟨R,hR⟩:=pairMode_pow_cutoff (1/4000) (20*8000^3) (by norm_num) (by positivity)
  refine ⟨R+2,?_⟩
  intro p q hp hpq
  have hp2:2≤p:=by omega
  have hp0:0<(p:ℝ):=by positivity
  have hp1:1≤(p:ℝ):=by exact_mod_cast (show 1≤p by omega)
  have hq1:1≤(q:ℝ):=by exact_mod_cast (show 1≤q by omega)
  have h:=pairMode_log_pow_bound (p:=(p:ℝ)) (a:=1/4000) (by exact_mod_cast hp2) (by norm_num) (by norm_num)
  have hlog:0≤Real.log ((p:ℝ)+2):=Real.log_nonneg (by linarith)
  have hh:=pow_le_pow_left₀ hlog h 3
  have hlarge:=hR p (by omega)
  have hpow: (p:ℝ)^(1/1000:ℝ)=((p:ℝ)^(1/4000:ℝ))^4:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul hp0.le]; norm_num
  have hpos:0<(p:ℝ)^(1/4000:ℝ):=by positivity
  have hL:Real.log ((p:ℝ)+2)^3≤(p:ℝ)^(1/1000:ℝ)/20:=by
    rw [hpow]
    norm_num at hh hlarge
    nlinarith [mul_le_mul_of_nonneg_right hlarge (show 0≤((p:ℝ)^(1/4000:ℝ))^3 by positivity)]
  have hpq':(p:ℝ)^(1/1000:ℝ)≤(q:ℝ)^(1/1000:ℝ):=Real.rpow_le_rpow hp0.le (Nat.cast_le.mpr hpq) (by norm_num)
  have hqpow:1≤(q:ℝ)^(1/1000:ℝ):=Real.one_le_rpow hq1 (by norm_num)
  have hfloor:(q:ℝ)^(1/1000:ℝ)<(wickJ q:ℝ)+1:=Nat.lt_floor_add_one _
  have hfloor1:1≤(wickJ q:ℝ):=by exact_mod_cast (Nat.le_floor hqpow : 1≤⌊(q:ℝ)^(1/1000:ℝ)⌋₊)
  have hqpow' : (q:ℝ)^(1/1000:ℝ)≤q:=by
    have h:=Real.rpow_le_rpow_of_exponent_le hq1 (show (1/1000:ℝ)≤1 by norm_num)
    rwa [Real.rpow_one] at h
  have hpstep:=Real.rpow_le_rpow_of_exponent_le hp1 (show (1/1000:ℝ)≤1/3 by norm_num)
  have hpstep0:0≤(p:ℝ)^(1/1000:ℝ):=by positivity
  refine ⟨hL,?_,by positivity,?_,?_⟩ <;> linarith
end YangEvenCuts
