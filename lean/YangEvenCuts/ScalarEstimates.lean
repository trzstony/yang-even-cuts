import YangEvenCuts.Foundations
import Mathlib.Tactic.Linarith

/-! Scalar parts of §§1, 6, 7, 12, explicitly separated from the
operator arguments that supply their hypotheses.
-/
namespace YangEvenCuts

/-- The intersection of the two affine bounds in equation (6.2).
The hypotheses are precisely the two scalar operator estimates, not assumptions
of the final Yang theorem. Their operator proofs are a separate obligation. -/
theorem affine_intersection (n m g lam : ℝ) (hn : 0 < n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (h₁ : lam ≤ (n-m+1)*g/2) (h₂ : lam ≤ m-(m-1)*g/2) :
    lam ≤ m*(n-m+1)/n := by
  have hpos : 0 ≤ n-m+1 := by linarith
  by_cases h : g ≤ 2*m/n
  · calc
      lam ≤ (n-m+1)*g/2 := h₁
      _ ≤ (n-m+1)*(2*m/n)/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h hpos) (by norm_num)
      _ = m*(n-m+1)/n := by ring
  · have hg : 2*m/n ≤ g := le_of_lt (lt_of_not_ge h)
    have hmul := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hm)
    calc
      lam ≤ m-(m-1)*g/2 := h₂
      _ ≤ m-(m-1)*(2*m/n)/2 := by linarith
      _ = m*(n-m+1)/n := by field_simp; ring

/-- The determinant of the leading 2×2 covariance block, §7.3. -/
theorem covariance_det (r s t : ℝ) (hn : r+s+t ≠ 0) :
    let n := r+s+t
    (r-r*r/n)*(s-s*s/n)-(r*s/n)^2 = r*s*t/n := by
  dsimp
  field_simp
  <;> ring

/-- The squared absolute correlation is at most 1/4 in the sorted regime,
as used in §7.2. Positivity is retained for the ratio. -/
theorem covariance_corr_sq (r s t : ℝ) (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t) :
    r*s/((s+t)*(r+t)) ≤ 1/4 := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hden : 0 < (s+t)*(r+t) := by positivity
  apply (div_le_iff₀ hden).2
  have h₁ : 2*s ≤ s+t := by linarith
  have h₂ : 2*r ≤ r+t := by linarith
  have hmul := mul_le_mul h₁ h₂ (by positivity : 0 ≤ 2*r) (by positivity : 0 ≤ s+t)
  nlinarith

/-- The last inequality used in the separated-rigidity contradiction. -/
theorem twice_mul_sqrt_le (h Δ : ℝ) (hΔ : 0 ≤ Δ) :
    2*h*Real.sqrt Δ ≤ h^2+Δ := by
  nlinarith [sq_nonneg (h-Real.sqrt Δ), Real.sq_sqrt hΔ]

#print axioms affine_intersection
#print axioms covariance_det
#print axioms covariance_corr_sq
#print axioms twice_mul_sqrt_le

end YangEvenCuts
