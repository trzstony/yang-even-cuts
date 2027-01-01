import YangEvenCuts.ExponentialSandwich
import YangEvenCuts.NilpotentComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Finite spectral cosh quadratic form and exact derivatives of
g±(u)G(u). This supplies the differentiable comparison candidates. -/
namespace YangEvenCuts
open scoped BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def coshGram (A:EndOp E) (u:ℝ) : EndOp E :=
  spectralDiag A (fun z => Real.cosh (u*Real.sqrt z))

noncomputable def coshQuad (A:EndOp E) (x:E) (u:ℝ) : ℝ :=
  ∑ i, Real.cosh (u*spectralRate A i)*‖(gramBasis A).repr x i‖^2

noncomputable def coshQuadPrime (A:EndOp E) (x:E) (u:ℝ) : ℝ :=
  ∑ i, (spectralRate A i*Real.sinh (u*spectralRate A i))*‖(gramBasis A).repr x i‖^2

noncomputable def coshQuadSecond (A:EndOp E) (x:E) (u:ℝ) : ℝ :=
  ∑ i, (spectralRate A i)^2*Real.cosh (u*spectralRate A i)*‖(gramBasis A).repr x i‖^2

theorem coshQuad_as_inner (A:EndOp E) (x:E) (u:ℝ) :
    coshQuad A x u=(Inner.inner ℂ x (coshGram A u x)).re := by
  exact (spectralDiag_quadratic A (fun z => Real.cosh (u*Real.sqrt z)) x).symm

theorem coshQuad_deriv (A:EndOp E) (x:E) (u:ℝ) :
    HasDerivAt (coshQuad A x) (coshQuadPrime A x u) u := by
  unfold coshQuad coshQuadPrime
  apply HasDerivAt.fun_sum
  intro i _
  let d := spectralRate A i
  let c := ‖(gramBasis A).repr x i‖^2
  have h := (((hasDerivAt_id u).mul_const d).cosh).mul_const c
  simpa [d,c,mul_comm,mul_assoc,mul_left_comm] using h

theorem coshQuadPrime_deriv (A:EndOp E) (x:E) (u:ℝ) :
    HasDerivAt (coshQuadPrime A x) (coshQuadSecond A x u) u := by
  unfold coshQuadPrime coshQuadSecond
  apply HasDerivAt.fun_sum
  intro i _
  let d := spectralRate A i
  let c := ‖(gramBasis A).repr x i‖^2
  have h := ((HasDerivAt.const_mul d ((hasDerivAt_id u).mul_const d).sinh).mul_const c)
  simpa [d,c,pow_two,mul_comm,mul_assoc,mul_left_comm] using h

theorem coshQuad_zero (A:EndOp E) (x:E) : coshQuad A x 0=‖x‖^2 := by
  unfold coshQuad
  simp only [zero_mul,Real.cosh_zero,one_mul]
  rw [← EuclideanSpace.norm_sq_eq,(gramBasis A).repr.norm_map]

theorem coshQuadPrime_zero (A:EndOp E) (x:E) : coshQuadPrime A x 0=0 := by simp [coshQuadPrime]
theorem coshQuad_zero_input (A:EndOp E) (u:ℝ) : coshQuad A 0 u=0 := by simp [coshQuad]

noncomputable def compareScalar (K u:ℝ) : ℝ := 1+K*(u+u^2)

noncomputable def coshCompare (A:EndOp E) (K:ℝ) (x:E) (u:ℝ) : ℝ :=
  compareScalar K u*coshQuad A x u

noncomputable def coshComparePrime (A:EndOp E) (K:ℝ) (x:E) (u:ℝ) : ℝ :=
  K*(1+2*u)*coshQuad A x u+compareScalar K u*coshQuadPrime A x u

noncomputable def coshCompareSecond (A:EndOp E) (K:ℝ) (x:E) (u:ℝ) : ℝ :=
  2*K*coshQuad A x u+2*K*(1+2*u)*coshQuadPrime A x u+
    compareScalar K u*coshQuadSecond A x u

theorem compareScalar_deriv (K u:ℝ) : HasDerivAt (compareScalar K) (K*(1+2*u)) u := by
  unfold compareScalar
  have h := HasDerivAt.const_add 1 ((HasDerivAt.const_mul K
    ((hasDerivAt_id u).add (hasDerivAt_pow 2 u))))
  simpa using h

theorem coshCompare_deriv (A:EndOp E) (K:ℝ) (x:E) (u:ℝ) :
    HasDerivAt (coshCompare A K x) (coshComparePrime A K x u) u := by
  exact (compareScalar_deriv K u).mul (coshQuad_deriv A x u)

theorem coshComparePrime_deriv (A:EndOp E) (K:ℝ) (x:E) (u:ℝ) :
    HasDerivAt (coshComparePrime A K x) (coshCompareSecond A K x u) u := by
  have h1 : HasDerivAt (fun t:ℝ => K*(1+2*t)) (2*K) u := by
    have h := HasDerivAt.const_mul K (HasDerivAt.const_add 1 (HasDerivAt.const_mul 2 (hasDerivAt_id u)))
    simpa [id,mul_comm] using h
  have h := (h1.mul (coshQuad_deriv A x u)).add
    ((compareScalar_deriv K u).mul (coshQuadPrime_deriv A x u))
  convert h using 1
  · funext t; rfl
  · unfold coshCompareSecond; ring

theorem coshCompare_zero (A:EndOp E) (K:ℝ) (x:E) : coshCompare A K x 0=‖x‖^2 := by
  simp [coshCompare,compareScalar,coshQuad_zero]

theorem coshComparePrime_zero (A:EndOp E) (K:ℝ) (x:E) : coshComparePrime A K x 0=K*‖x‖^2 := by
  simp [coshComparePrime,compareScalar,coshQuad_zero,coshQuadPrime_zero]

theorem coshCompare_zero_input (A:EndOp E) (K u:ℝ) : coshCompare A K 0 u=0 := by
  simp [coshCompare,coshQuad_zero_input]

#print axioms coshComparePrime_deriv
end
end YangEvenCuts
