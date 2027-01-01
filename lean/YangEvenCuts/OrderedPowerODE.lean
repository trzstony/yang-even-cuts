import YangEvenCuts.BandWordAnalytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! §4 ordered power comparison: exact finite nilpotent ordered-power
quadratic form, initial data, and the differential identity.  All sums
are finite with an explicit nilpotence cutoff, not an unproved series
differentiation. -/
namespace YangEvenCuts
open scoped BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def orderedH (T : EndOp E) (m : ℕ) (x : E) (u : ℝ) : ℝ :=
  ∑ h ∈ Finset.range (m+1), u^(2*h) / ((2*h).factorial : ℝ) * ‖(T^h) x‖^2

noncomputable def orderedHPrime (T : EndOp E) (m : ℕ) (x:E) (u : ℝ) : ℝ :=
  ∑ h ∈ Finset.range m, u^(2*h+1) / ((2*h+1).factorial : ℝ) * ‖(T^(h+1)) x‖^2

theorem orderedH_zero (T : EndOp E) (m : ℕ) (x:E) : orderedH T m x 0 = ‖x‖^2 := by
  unfold orderedH
  rw [Finset.sum_eq_single 0]
  · simp
  · intro h _ hne
    have h' : 2*h ≠ 0 := by omega
    simp [h',zero_pow]
  · simp

theorem orderedHPrime_zero (T : EndOp E) (m : ℕ) (x:E) : orderedHPrime T m x 0 = 0 := by
  unfold orderedHPrime
  apply Finset.sum_eq_zero
  intro h _
  simp

theorem orderedH_nonneg (T : EndOp E) (m : ℕ) (x:E) (u:ℝ) :
    0 ≤ orderedH T m x u := by
  unfold orderedH
  apply Finset.sum_nonneg
  intro h _
  rw [pow_mul]
  positivity

theorem deriv_div_factorial_succ (u c : ℝ) (h : ℕ) :
    HasDerivAt (fun t : ℝ => t^(h+1) / ((h+1).factorial:ℝ) * c)
      (u^h/(h.factorial:ℝ)*c) u := by
  have hd := ((hasDerivAt_pow (h+1) u).div_const ((h+1).factorial:ℝ)).mul_const c
  convert hd using 1
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

theorem orderedH_hasDeriv (T : EndOp E) (m : ℕ) (x:E) (u:ℝ) :
    HasDerivAt (orderedH T m x) (orderedHPrime T m x u) u := by
  have hfun : orderedH T m x =
      fun t => ‖x‖^2 + ∑ h ∈ Finset.range m, t^(2*h+2) /
        ((2*h+2).factorial:ℝ) * ‖(T^(h+1)) x‖^2 := by
    funext t
    unfold orderedH
    rw [Finset.sum_range_succ']
    simp only [mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,
      one_apply_eq_self,one_mul]
    rw [add_comm]
    congr 1
  rw [hfun]
  have hh (h : ℕ) : HasDerivAt
      (fun t : ℝ => t^(2*h+2)/((2*h+2).factorial:ℝ)*‖(T^(h+1)) x‖^2)
      (u^(2*h+1)/((2*h+1).factorial:ℝ)*‖(T^(h+1)) x‖^2) u :=
    deriv_div_factorial_succ u _ (2*h+1)
  simpa [orderedHPrime] using (HasDerivAt.const_add (‖x‖^2)
    (HasDerivAt.fun_sum (fun h _ => hh h)))

/-- H''(u)[x]=H(u)[T x], provided the finite cutoff is nilpotent. -/
theorem orderedHPrime_hasDeriv (T : EndOp E) (m : ℕ) (x:E) (u:ℝ)
    (hnil : T^(m+1)=0) :
    HasDerivAt (orderedHPrime T m x) (orderedH T m (T x) u) u := by
  have hh (h : ℕ) : HasDerivAt
      (fun t : ℝ => t^(2*h+1)/((2*h+1).factorial:ℝ)*‖(T^(h+1)) x‖^2)
      (u^(2*h)/((2*h).factorial:ℝ)*‖(T^(h+1)) x‖^2) u :=
    deriv_div_factorial_succ u _ (2*h)
  have hd := HasDerivAt.fun_sum (u:=Finset.range m) (fun h _ => hh h)
  have he : orderedH T m (T x) u =
      ∑ h ∈ Finset.range m, u^(2*h)/((2*h).factorial:ℝ)*‖(T^(h+1)) x‖^2 := by
    unfold orderedH
    rw [Finset.sum_range_succ]
    have ht (h : ℕ) : (T^h) (T x) = (T^(h+1)) x := by rw [pow_succ,mul_apply_eq_comp]
    simp only [ht,hnil,LinearMap.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  rw [he]
  exact hd

#print axioms orderedH_hasDeriv
#print axioms orderedHPrime_hasDeriv
end
end YangEvenCuts
