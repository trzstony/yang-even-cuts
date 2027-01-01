import YangEvenCuts.WickFamilyMomentBound
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace YangEvenCuts
open Set MeasureTheory Complex
open scoped BigOperators

/-- For the standard circular complex Gaussian, the squared radius has
unit exponential law, independently of the uniform angular coordinate. -/
theorem wickGaussian_radial_factorial (k:ℕ) :
    (∫ r in Ioi (0:ℝ),Real.exp (-r)*r^k)=k.factorial := by
  have hh:=Real.Gamma_eq_integral (s:=(k:ℝ)+1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right] at hh
  simp only [Real.rpow_natCast] at hh
  exact hh.symm

noncomputable def wickGaussianAngular (p:ℤ) : ℂ :=
  ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ t:ℝ in 0..(2*Real.pi),Complex.exp (((p:ℂ)*Complex.I)*t))

theorem wickGaussian_angular (p:ℤ) :
    wickGaussianAngular p=if p=0 then 1 else 0 := by
  unfold wickGaussianAngular
  by_cases hp:p=0
  · subst p
    simp only [Int.cast_zero,zero_mul,Complex.exp_zero,if_pos rfl,intervalIntegral.integral_const]
    simp [sub_zero,Algebra.smul_def]
    have hp : (Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
  · rw [if_neg hp]
    have hp':(p:ℂ)≠0:=by exact_mod_cast hp
    rw [integral_exp_mul_complex (mul_ne_zero hp' Complex.I_ne_zero)]
    have he:Complex.exp (((p:ℂ)*Complex.I)*((2*Real.pi:ℝ):ℂ))=1:=by
      rw [show (((p:ℂ)*Complex.I)*((2*Real.pi:ℝ):ℂ))=(p:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring,Complex.exp_int_mul,Complex.exp_two_pi_mul_I]
      simp
    rw [he]
    simp

noncomputable def wickGaussianMonomial (k l:ℕ) : ℂ :=
  ((∫ r in Ioi (0:ℝ),Real.exp (-r)*r^(((k:ℝ)+l)/2):ℝ):ℂ)*
    wickGaussianAngular ((k:ℤ)-(l:ℤ))

theorem wickGaussian_monomial (k l:ℕ) :
    wickGaussianMonomial k l=if k=l then (k.factorial:ℂ) else 0 := by
  unfold wickGaussianMonomial
  rw [wickGaussian_angular]
  by_cases h:k=l
  · subst l
    simp only [if_pos rfl,sub_self,mul_one]
    rw [show ((k:ℝ)+k)/2=(k:ℝ) by ring]
    simp only [Real.rpow_natCast]
    rw [wickGaussian_radial_factorial,Complex.ofReal_natCast]
    simp
  · have h':(k:ℤ)-(l:ℤ)≠0:=by exact sub_ne_zero.mpr (by exact_mod_cast h)
    rw [if_neg h,if_neg h',mul_zero]

end YangEvenCuts
