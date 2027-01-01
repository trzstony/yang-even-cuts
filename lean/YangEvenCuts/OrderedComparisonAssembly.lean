import YangEvenCuts.CoshQuadratic
import YangEvenCuts.CoshScalarBounds

/-! Assembly of the ordered-power comparison once the signed
differential residuals are proved. The exact constants 1/4 and 2
are retained. -/
namespace YangEvenCuts
open scoped BigOperators
open Set
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def expGramQuad (A:EndOp E) (x:E) (u:ℝ) : ℝ :=
  ∑ i, Real.exp (u*spectralRate A i)*‖(gramBasis A).repr x i‖^2

theorem expGramQuad_inner (A:EndOp E) (x:E) (u:ℝ) :
    expGramQuad A x u=(Inner.inner ℂ x (expGram A u x)).re :=
  (spectralDiag_quadratic A (fun z => Real.exp (u*Real.sqrt z)) x).symm

theorem coshQuad_sandwich (A:EndOp E) (x:E) (u:ℝ) (hu:0≤u) :
    expGramQuad A x u/2≤coshQuad A x u ∧ coshQuad A x u≤expGramQuad A x u := by
  unfold expGramQuad coshQuad
  constructor
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum; intro i _
    calc
      _ = (Real.exp (u*spectralRate A i)/2)*‖(gramBasis A).repr x i‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (cosh_exp_sandwich _ (by unfold spectralRate; positivity)).1 (sq_nonneg _)
  · apply Finset.sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_right (cosh_exp_sandwich _ (by unfold spectralRate; positivity)).2 (sq_nonneg _)

theorem ordered_comparison_from_residual (A T:EndOp E) (m:ℕ) (hnil:T^(m+1)=0)
    (a K:ℝ) (ha:0≤a) (hK:0≤K) (hsmall:K*(a+a^2)≤1/2)
    (hplus:∀ x u,u∈Icc 0 a → coshCompare A K (T x) u≤coshCompareSecond A K x u)
    (hminus:∀ x u,u∈Icc 0 a → coshCompareSecond A (-K) x u≤coshCompare A (-K) (T x) u)
    (x:E) (u:ℝ) (hu:u∈Icc 0 a) :
    expGramQuad A x u/4≤orderedH T m x u ∧ orderedH T m x u≤2*expGramQuad A x u := by
  have hU := orderedH_upper_comparison T m hnil a ha (coshCompare A K) (coshComparePrime A K)
    (coshCompareSecond A K) (coshCompare_deriv A K) (coshComparePrime_deriv A K)
    hplus (by intro x; rw [coshCompare_zero])
    (by intro x; rw [coshComparePrime_zero]; positivity) (coshCompare_zero_input A K) x u hu
  have hL := orderedH_lower_comparison T m hnil a ha (coshCompare A (-K)) (coshComparePrime A (-K))
    (coshCompareSecond A (-K)) (coshCompare_deriv A (-K)) (coshComparePrime_deriv A (-K))
    hminus (by intro x; rw [coshCompare_zero])
    (by intro x; rw [coshComparePrime_zero]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    (coshCompare_zero_input A (-K)) x u hu
  have hsmall' : K*(u+u^2)≤1/2 := by
    have hh : u+u^2≤a+a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤a+u by linarith [hu.1])]
    exact (mul_le_mul_of_nonneg_left hh hK).trans hsmall
  have hcosh := coshQuad_sandwich A x u hu.1
  have hpos : 0≤expGramQuad A x u := by unfold expGramQuad; positivity
  have hc : 0≤coshQuad A x u := by linarith [hcosh.1]
  unfold coshCompare compareScalar at hU hL
  constructor <;> nlinarith [mul_nonneg (show 0≤1/2-K*(u+u^2) by linarith) hc,
    mul_nonneg (show 0≤1-K*(u+u^2) by linarith) hc]

#print axioms ordered_comparison_from_residual
end
end YangEvenCuts
