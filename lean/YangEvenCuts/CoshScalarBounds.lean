import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Elementary scalar hyperbolic estimates used in the differential
residual comparison. -/
namespace YangEvenCuts

theorem cosh_exp_sandwich (t:ℝ) (ht:0≤t) :
    Real.exp t/2≤Real.cosh t ∧ Real.cosh t≤Real.exp t := by
  rw [Real.cosh_eq]
  have h := Real.exp_monotone (show -t≤t by linarith)
  have hp := Real.exp_pos (-t)
  constructor <;> linarith

theorem sinh_cosh_ratio_lower (t u:ℝ) (hu:0≤u) (hu1:u≤1/2) (hut:u≤t) :
    u/2≤Real.sinh t/Real.cosh t := by
  have ht : 0≤t := hu.trans hut
  have hExp := Real.add_one_le_exp (2*t)
  have hExpU := Real.exp_monotone (show 2*u≤2*t by linarith)
  have heU : 1+2*u≤Real.exp (2*t) := (by linarith [Real.add_one_le_exp (2*u)] : 1+2*u≤Real.exp (2*u)) |>.trans hExpU
  have hE : 0<Real.exp (2*t) := Real.exp_pos _
  have hInv : Real.exp (-2*t)≤(1+2*u)⁻¹ := by
    rw [show -2*t=-(2*t) by ring,Real.exp_neg]
    exact (inv_le_inv₀ hE (by positivity : 0<1+2*u)).mpr heU
  have hInv1 : (1+2*u)⁻¹≤1-u := by
    rw [← one_div]
    apply (div_le_iff₀ (by positivity : 0<1+2*u)).mpr
    change 1 ≤ (1-u)*(1+2*u)
    nlinarith [mul_nonneg hu (show 0≤1-2*u by linarith)]
  have hZ : Real.exp (-2*t)≤1-u := hInv.trans hInv1
  have hZ1 : Real.exp (-2*t)≤1 := by
    rw [← Real.exp_zero]
    exact Real.exp_monotone (by linarith)
  have hrat : Real.sinh t/Real.cosh t =
    (1-Real.exp (-2*t))/(1+Real.exp (-2*t)) := by
    rw [Real.sinh_eq,Real.cosh_eq]
    have h0 : Real.exp t≠0 := (Real.exp_pos _).ne'
    have h00 : Real.exp (-t) / Real.exp t=Real.exp (-2*t) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← h00]
    field_simp
  rw [hrat]
  apply (le_div_iff₀ (by positivity : 0<1+Real.exp (-2*t))).mpr
  have hp := mul_le_mul_of_nonneg_left hZ1 hu
  nlinarith

#print axioms sinh_cosh_ratio_lower
end YangEvenCuts
