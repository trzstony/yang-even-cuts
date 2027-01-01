import YangEvenCuts.GramSquareRoot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite spectral exponential sandwich and Duhamel identity. The
operator-valued series is replaced by the exact finite spectral sum
with Bochner integration, valid on every finite-dimensional Hilbert space. -/
namespace YangEvenCuts
open scoped BigOperators Interval
open MeasureTheory Set

section
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def sandwich (d : ι→ℝ) (B:ι→ι→E) (u v:ℝ) : E :=
  ∑ i, ∑ j, Real.exp ((u-v)*d i + v*d j) • B i j

noncomputable def sandwichResidual (d : ι→ℝ) (B:ι→ι→E) (u v:ℝ) : E :=
  ∑ i, ∑ j, ((d j-d i)*Real.exp ((u-v)*d i + v*d j)) • B i j

theorem sandwich_hasDeriv (d : ι→ℝ) (B:ι→ι→E) (u v:ℝ) :
    HasDerivAt (sandwich d B u) (sandwichResidual d B u v) v := by
  unfold sandwich sandwichResidual
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h₁ : HasDerivAt (fun t:ℝ => (u-t)*d i+t*d j) (d j-d i) v := by
    have h := (((hasDerivAt_id v).const_sub u).mul_const (d i)).add
      ((hasDerivAt_id v).mul_const (d j))
    convert h using 1
    · funext t
      simp
    · ring
  have h₂ := h₁.exp.smul_const (B i j)
  simpa only [mul_comm] using h₂

theorem sandwichResidual_continuous (d : ι→ℝ) (B:ι→ι→E) (u:ℝ) :
    Continuous (sandwichResidual d B u) := by
  unfold sandwichResidual
  fun_prop

theorem sandwich_integral (d:ι→ℝ) (B:ι→ι→E) (u:ℝ) :
    (∫ v in 0..u, sandwichResidual d B u v)=sandwich d B u u-sandwich d B u 0 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := sandwich d B u) (f' := sandwichResidual d B u)
    (fun v _ => sandwich_hasDeriv d B u v)
    ((sandwichResidual_continuous d B u).intervalIntegrable _ _)

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def expGram (A:EndOp E) (u:ℝ) : EndOp E :=
  spectralDiag A (fun z => Real.exp (u*Real.sqrt z))

noncomputable def spectralRate (A:EndOp E) (i:Fin (Module.finrank ℂ E)) : ℝ :=
  Real.sqrt (gramEigenvalues A i+1)

theorem expGram_zero (A:EndOp E) : expGram A 0=1 := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [expGram,spectralDiag_repr,one_apply_eq_self]
  norm_num

theorem expGram_sum (A:EndOp E) (u:ℝ) (x:E) :
    expGram A u x=∑ i, Real.exp (u*spectralRate A i) •
      ((gramBasis A).repr x i • gramBasis A i) := by
  rw [← (gramBasis A).sum_repr (expGram A u x)]
  apply Finset.sum_congr rfl; intro i _
  rw [expGram,spectralDiag_repr]
  change ((Real.exp (u*spectralRate A i):ℂ)*(gramBasis A).repr x i) • gramBasis A i = _
  rw [mul_smul]
  rfl

theorem gramD_sum (A:EndOp E) (x:E) :
    gramD A x=∑ i, spectralRate A i • ((gramBasis A).repr x i • gramBasis A i) := by
  rw [← (gramBasis A).sum_repr (gramD A x)]
  apply Finset.sum_congr rfl; intro i _
  rw [gramD,spectralDiag_repr]
  change ((spectralRate A i:ℂ)*(gramBasis A).repr x i) • gramBasis A i = _
  rw [mul_smul]
  rfl

theorem expGram_band_mem (A:EndOp E) (u j:ℝ) (x:E) (hx:x∈gramBand A j) :
    expGram A u x∈gramBand A j := by
  intro i hi
  rw [expGram,spectralDiag_repr,hx i hi,mul_zero]

theorem expGram_band_norm (A:EndOp E) (u j:ℝ) (hu:0≤u) (hj:1≤j)
    (x:E) (hx:x∈gramBand A j) :
    ‖expGram A u x‖≤Real.exp (u*(j+1))*‖x‖ := by
  have hsq : ‖expGram A u x‖^2≤(Real.exp (u*(j+1))*‖x‖)^2 := by
    rw [← (gramBasis A).repr.norm_map (expGram A u x),← (gramBasis A).repr.norm_map x,
      EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [expGram,spectralDiag_repr,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _),mul_pow]
    by_cases hi : j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
    · have h := Real.sqrt_le_sqrt hi.2.le
      rw [Real.sqrt_sq (by linarith : 0≤j+1)] at h
      have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) hh 2) (sq_nonneg _)
    · rw [hx i hi,norm_zero]; simp
  exact le_of_sq_le_sq hsq (by positivity)

noncomputable def sandwichCoeff (A X:EndOp E) (x:E)
    (i j:Fin (Module.finrank ℂ E)) : E :=
  (((gramBasis A).repr x j)*((gramBasis A).repr (X (gramBasis A j)) i)) • gramBasis A i

#print axioms sandwich_integral
#print axioms expGram_band_norm
end
end YangEvenCuts
