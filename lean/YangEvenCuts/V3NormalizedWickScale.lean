import YangEvenCuts.WickInductionScale
namespace YangEvenCuts

/-- v3 §5.2: the norm scale uses q and the order cutoff J separately.
This holds for every q and has no upper growth restriction on q. -/
theorem v3_wickT_lower (B q:ℝ) (J a:ℕ) (hq:0<q) (hB:q/4≤B)
    (hJ:1≤J) (ha:a≤2*J):
    Real.sqrt ((q/(4*(J:ℝ)))^(a/2))≤wickT B J a:=by
  have hJr:0<(J:ℝ):=by exact_mod_cast (show 0<J by omega)
  have hJ1:1≤(J:ℝ):=by exact_mod_cast hJ
  have hB0:0<B:=by linarith
  have hhalf:a/2≤J:=by omega
  let j:=a/2
  have hfac:(j.factorial:ℝ)≤(J:ℝ)^j:=by
    calc
      _≤(j:ℝ)^j:=by exact_mod_cast Nat.factorial_le_pow j
      _≤_:=(pow_le_pow_left₀ (by positivity) (by exact_mod_cast hhalf) _)
  have hpow:(q/(4*(J:ℝ)))^j*(j.factorial:ℝ)≤B^j:=by
    calc
      _≤(q/(4*(J:ℝ)))^j*(J:ℝ)^j:=mul_le_mul_of_nonneg_left hfac (by positivity)
      _=(q/4)^j:=by rw [←mul_pow]; congr 1; field_simp
      _≤B^j:=pow_le_pow_left₀ (by positivity) hB _
  have hl:Real.sqrt ((q/(4*(J:ℝ)))^j)≤wickEvenT B j:=by
    unfold wickEvenT
    apply Real.sqrt_le_sqrt
    exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos j)).mpr hpow
  unfold wickT
  split_ifs
  · exact hl
  · exact hl.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith : (1:ℝ)≤3*J))

/-- The positive q power really cancels in every lower-degree word,
including commutator outputs with h<a. -/
theorem v3_wick_q_cancellation (q:ℝ) (h a:ℕ) (hq:1≤q) (ha:h≤a):
    q^(h/2)/q^(a/2)≤1:=by
  exact (div_le_one (pow_pos (by linarith) _)).mpr (pow_le_pow_right₀ hq (Nat.div_le_div_right ha))


noncomputable def v3CrudeScale (q:ℝ) (J a:ℕ) : ℝ :=
  (100*(J:ℝ))^a*Real.sqrt (q^(a/2))

theorem v3CrudeScale_nonneg {q:ℝ} (_hq:0≤q) (J a:ℕ) : 0≤v3CrudeScale q J a:=by
  unfold v3CrudeScale
  positivity

/-- The normalization cancels q uniformly, even for lower degree outputs. -/
theorem v3_normalized_ratio (B q:ℝ) (J h a:ℕ) (hq:1≤q) (hB:q/4≤B)
    (hJ:1≤J) (hh:h≤a) (ha:a≤2*J):
    v3CrudeScale q J h / wickT B J a ≤
      (100*(J:ℝ))^(2*J)*Real.sqrt ((4*(J:ℝ))^J) := by
  have hJr:1≤(J:ℝ):=by exact_mod_cast hJ
  have hJ0:0<(J:ℝ):=by linarith
  have hq0:0<q:=by linarith
  have hB0:0<B:=by linarith
  have hT:=wickT_pos hB0 hJ a
  have hTlow:=v3_wickT_lower B q J a hq0 hB hJ ha
  have hqpow:q^(h/2)≤q^(a/2):=pow_le_pow_right₀ hq (Nat.div_le_div_right hh)
  have hfac:(4*(J:ℝ))^(a/2)≤(4*(J:ℝ))^J:=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hs:Real.sqrt (q^(h/2))≤Real.sqrt ((4*(J:ℝ))^J)*wickT B J a:=by
    calc
      _≤Real.sqrt (q^(a/2)):=Real.sqrt_le_sqrt hqpow
      _=Real.sqrt ((4*(J:ℝ))^(a/2))*Real.sqrt ((q/(4*(J:ℝ)))^(a/2)):=by
        rw [←Real.sqrt_mul (by positivity),←mul_pow]
        congr 2
        field_simp
      _≤_:=mul_le_mul (Real.sqrt_le_sqrt hfac) hTlow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (div_le_iff₀ hT).2
  unfold v3CrudeScale
  calc
    _≤(100*(J:ℝ))^(2*J)*(Real.sqrt ((4*(J:ℝ))^J)*wickT B J a):=
      mul_le_mul (pow_le_pow_right₀ (by linarith) (hh.trans ha)) hs (Real.sqrt_nonneg _) (by positivity)
    _=_:=by ring

end YangEvenCuts
