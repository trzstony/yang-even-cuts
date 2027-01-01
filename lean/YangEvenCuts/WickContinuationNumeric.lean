import YangEvenCuts.WickContinuation

namespace YangEvenCuts

noncomputable def wickDelta (q:ℕ) : ℝ := Real.exp (-(q:ℝ)^(1/16:ℝ))
noncomputable def wickCrudeK (q J:ℕ) : ℝ := (q:ℝ)^(12*J)

theorem wickCrudeK_ge_one (q J:ℕ) (hq:1≤q) : 1≤wickCrudeK q J :=
  one_le_pow₀ (by exact_mod_cast hq)

theorem wickDelta_lt_one {q:ℕ} (hq:0<q) : wickDelta q<1 := by
  unfold wickDelta
  calc
    _ < Real.exp 0:=Real.exp_lt_exp.mpr (neg_lt_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hq) _))
    _ = 1:=Real.exp_zero

theorem wickCrudeK_theta_le_delta {q:ℕ} (hq:2≤q)
    (hbig:600002≤(q:ℝ)^(1/1000:ℝ)) : wickCrudeK q (wickJ q)*wickClassTheta q≤wickDelta q := by
  let x:ℝ:=q
  have hx:1≤x:=by dsimp [x]; exact_mod_cast (show 1≤q by omega)
  have hx0:0<x:=by linarith
  have hJ:(wickJ q:ℝ)≤x^(1/1000:ℝ):=Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hlog:Real.log x≤1000*x^(1/1000:ℝ):=by
    have :=Real.log_le_rpow_div (show 0≤x by positivity) (show (0:ℝ)<1/1000 by norm_num)
    linarith
  have hprod:12*(wickJ q:ℝ)*Real.log x≤12000*x^(2/1000:ℝ):=by
    calc
      _ ≤ 12*x^(1/1000:ℝ)*(1000*x^(1/1000:ℝ)):=by gcongr
      _ = 12000*x^(2/1000:ℝ):=by
        rw [show (2/1000:ℝ)=1/1000+1/1000 by norm_num,Real.rpow_add hx0]; ring
  have hpow (a c:ℝ) (h:a≤c):x^a≤x^c:=Real.rpow_le_rpow_of_exponent_le hx h
  have hsum:12000*x^(2/1000:ℝ)+x^(1/16:ℝ)≤x^(1/15:ℝ):=by
    calc
      _ ≤ 12000*x^(1/15-1/1000:ℝ)+x^(1/15-1/1000:ℝ):=by gcongr <;> norm_num
      _ = 12001*x^(1/15-1/1000:ℝ):=by ring
      _ ≤ x^(1/1000:ℝ)*x^(1/15-1/1000:ℝ):=by gcongr; dsimp [x]; linarith
      _ = _:=by rw [←Real.rpow_add hx0]; norm_num
  unfold wickCrudeK wickClassTheta wickDelta
  change x^(12*wickJ q)*Real.exp (-(x^(1/15:ℝ)))≤Real.exp (-(x^(1/16:ℝ)))
  have he:x^(12*wickJ q)=Real.exp (((12*wickJ q:ℕ):ℝ)*Real.log x):=by rw [Real.exp_nat_mul,Real.exp_log hx0]
  rw [he,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

end YangEvenCuts
