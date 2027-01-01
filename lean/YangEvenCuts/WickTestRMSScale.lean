import YangEvenCuts.WickInitialAlphaBounds

namespace YangEvenCuts

theorem wickInitial_rms_eq {q:ℕ} (hq:2≤q) {c:ℝ} (hc:0<c) :
    4*(q:ℝ)^(1/14:ℝ)/wickInitialAlpha q c=
      (4/c)*(q:ℝ)^(9/28:ℝ)*Real.log ((q:ℝ)+2) := by
  have hq':0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hl:0<Real.log ((q:ℝ)+2):=by linarith [wickInitial_log_half hq]
  unfold wickInitialAlpha
  rw [Real.rpow_neg hq'.le]
  rw [div_div_eq_mul_div]
  have hpow: (q:ℝ)^(1/14:ℝ)*(q:ℝ)^(1/4:ℝ)=(q:ℝ)^(9/28:ℝ):=by
    rw [←Real.rpow_add hq']; norm_num
  have hp:0<(q:ℝ)^(1/4:ℝ):=Real.rpow_pos_of_pos hq' _
  field_simp [hc.ne',hp.ne']
  rw [←hpow]

theorem wickInitial_log_bound_small {q:ℕ} (hq:2≤q) :
    Real.log ((q:ℝ)+2)≤336*(q:ℝ)^(1/168:ℝ) := by
  have hq':2≤(q:ℝ):=by exact_mod_cast hq
  have h:=Real.log_le_rpow_div (show 0≤(q:ℝ)+2 by positivity) (show (0:ℝ)<1/168 by norm_num)
  have hpow:((q:ℝ)+2)^(1/168:ℝ)≤2*(q:ℝ)^(1/168:ℝ):=by
    calc
      _ ≤ (2*(q:ℝ))^(1/168:ℝ):=Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2:ℝ)^(1/168:ℝ)*(q:ℝ)^(1/168:ℝ):=Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) (show (1/168:ℝ)≤1 by norm_num)
            rwa [Real.rpow_one] at hh)
        (by positivity)
  linarith

theorem wickInitial_rms_eventual (c B:ℝ) (hc:0<c) (hB:0<B) :
    ∃ Q:ℕ, ∀ q:ℕ,Q≤q→
      4*(q:ℝ)^(1/14:ℝ)/wickInitialAlpha q c≤(q:ℝ)^(1/3:ℝ)/B := by
  let z:ℝ:=((1344*B/c)+1)^168
  refine ⟨⌈z⌉₊+2,?_⟩
  intro q hq
  have hq2:2≤q:=by omega
  have hq':0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hz:z≤(q:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈z⌉₊≤q by omega))
  have hbase:0≤1344*B/c+1:=by positivity
  have hpow:1344*B/c≤(q:ℝ)^(1/168:ℝ):=by
    have he:z^(1/168:ℝ)=1344*B/c+1:=by
      dsimp only [z]
      rw [←Real.rpow_natCast,←Real.rpow_mul hbase]
      norm_num
    have hh:=Real.rpow_le_rpow (show 0≤z by positivity) hz (show 0≤(1/168:ℝ) by norm_num)
    rw [he] at hh
    linarith
  rw [wickInitial_rms_eq hq2 hc]
  calc
    _ ≤ (4/c)*(q:ℝ)^(9/28:ℝ)*(336*(q:ℝ)^(1/168:ℝ)) :=
      mul_le_mul_of_nonneg_left (wickInitial_log_bound_small hq2) (by positivity)
    _ = (1344/c)*(q:ℝ)^(55/168:ℝ) := by
      have he := Real.rpow_add hq' (9/28) (1/168)
      have he':9/28+(1/168:ℝ)=55/168:=by norm_num
      rw [he'] at he
      rw [he]
      ring
    _ ≤ ((q:ℝ)^(1/168:ℝ)/B)*(q:ℝ)^(55/168:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (le_div_iff₀ hB).mpr
      convert hpow using 1 <;> ring
    _ = _ := by
      rw [div_mul_eq_mul_div,←Real.rpow_add hq']
      norm_num

end YangEvenCuts
