import YangEvenCuts.PrimitiveNormalized

namespace YangEvenCuts
open scoped BigOperators

theorem pairMode_factor_lower (x:ℝ) (hx:0≤x) (hx':x≤1/2) :
    Real.exp (-2*x)≤1-x := by
  have hpos:0<1-x:=by linarith
  have hlog:=Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hdiv:(1-x)⁻¹-1≤2*x:=by
    rw [inv_eq_one_div,sub_le_iff_le_add]
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg hx (show 0≤1-2*x by linarith)]
  have hh:-2*x≤Real.log (1-x):=by linarith
  exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log hpos)

theorem pairMode_descFactorial_lower {q j:ℕ} (hq:0<q) (hj:2*j≤q) :
    (q:ℝ)^j≤(q.descFactorial j:ℝ)*Real.exp ((j:ℝ)^2/q):=by
  have hq0:0<(q:ℝ):=by exact_mod_cast hq
  induction j with
  | zero=>simp
  | succ j ih=>
    have hjq:j≤q:=by omega
    have hjr:(j:ℝ)≤q/2:=by
      have h:(2:ℝ)*j≤q:=by exact_mod_cast (show 2*j≤q by omega)
      linarith
    have hx:(j:ℝ)/q≤1/2:=(div_le_iff₀ hq0).mpr (by linarith)
    have hf:=pairMode_factor_lower ((j:ℝ)/q) (by positivity) hx
    have hfactor: (q:ℝ)≤((q-j:ℕ):ℝ)*Real.exp (2*(j:ℝ)/q):=by
      rw [Nat.cast_sub hjq]
      have hh:=mul_le_mul_of_nonneg_right hf (Real.exp_nonneg (2*(j:ℝ)/q))
      rw [←Real.exp_add,show -2*((j:ℝ)/q)+2*(j:ℝ)/q=0 by ring,Real.exp_zero] at hh
      have hh':(q:ℝ)≤(q:ℝ)*((1-(j:ℝ)/q)*Real.exp (2*(j:ℝ)/q)):=by simpa using mul_le_mul_of_nonneg_left hh hq0.le
      convert hh' using 1
      field_simp
    have hprev:=ih (by omega)
    rw [pow_succ,Nat.descFactorial_succ,Nat.cast_mul]
    calc
      _ ≤ ((q.descFactorial j:ℝ)*Real.exp ((j:ℝ)^2/q))*(((q-j:ℕ):ℝ)*Real.exp (2*(j:ℝ)/q)):=by
        exact mul_le_mul hprev hfactor (by positivity) (by positivity)
      _ = ((q-j:ℕ):ℝ)*(q.descFactorial j:ℝ)*Real.exp (((j:ℝ)^2+2*j)/q):=by
        rw [show ((j:ℝ)^2+2*j)/q=(j:ℝ)^2/q+2*(j:ℝ)/q by ring,Real.exp_add]; ring
      _ ≤ _:=by
        gcongr
        push_cast
        nlinarith [show 0≤(q:ℝ)⁻¹ by positivity]

end YangEvenCuts
