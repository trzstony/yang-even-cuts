import YangEvenCuts.WickFiniteConvolution
import YangEvenCuts.FlatCounting

namespace YangEvenCuts
open scoped BigOperators

theorem factorial_double_ratio (k l:ℕ) :
    (k+l).factorial^2*(2*k).factorial≤(2*(k+l)).factorial*k.factorial^2 := by
  induction l with
  | zero=>simp [mul_comm]
  | succ l ih=>
    rw [show k+(l+1)=k+l+1 by omega,Nat.factorial_succ,
      show 2*(k+l+1)=2*(k+l)+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    have h:(k+l+1)^2≤(2*(k+l)+1+1)*(2*(k+l)+1):=by nlinarith
    calc
      _ = (k+l+1)^2*((k+l).factorial^2*(2*k).factorial):=by ring
      _ ≤ ((2*(k+l)+1+1)*(2*(k+l)+1))*((2*(k+l)).factorial*k.factorial^2):=Nat.mul_le_mul h ih
      _ = _:=by ring

theorem factorial_double_binomial (h l:ℕ) (hl:l≤h) :
    ((h.choose l:ℝ)*(l.factorial:ℝ))^2*((2*(h-l)).factorial:ℝ)≤((2*h).factorial:ℝ) := by
  have hchoose:=Nat.choose_mul_factorial_mul_factorial hl
  have hprod:(h.factorial:ℝ)/((h-l).factorial:ℝ)=(h.choose l:ℝ)*(l.factorial:ℝ):=by
    apply (div_eq_iff (by positivity)).mpr
    exact_mod_cast hchoose.symm
  have hmono : (h.factorial:ℝ)^2*((2*(h-l)).factorial:ℝ)≤
      ((2*h).factorial:ℝ)*((h-l).factorial:ℝ)^2:=by
    have hh:=factorial_double_ratio (h-l) l
    rw [show h-l+l=h by omega] at hh
    exact_mod_cast hh
  rw [←hprod,div_pow,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr hmono

theorem factorial_weight_bound (h l:ℕ) (hl:l≤h) :
    (h.choose l:ℝ)*Real.sqrt ((2*(h-l)).factorial:ℝ)≤
       Real.sqrt ((2*h).factorial:ℝ)/(l.factorial:ℝ) := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hh:=factorial_double_binomial h l hl
  convert hh using 1 <;> ring

end YangEvenCuts
