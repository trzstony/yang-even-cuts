import YangEvenCuts.RealComplexification
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Genuine complex spectral conjugation in an orthonormal
eigenbasis of the real diagonal D. -/
namespace YangEvenCuts
open scoped BigOperators Matrix
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

noncomputable def complexDiagonalExp (d:ι→ℝ) (z:ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => Complex.exp (z*(d i:ℂ))

noncomputable def complexSandwich (M:Matrix ι ι ℂ) (d:ι→ℝ) (z:ℂ) : Matrix ι ι ℂ :=
  fun i j => M i j*Complex.exp (z*((d i-d j:ℝ):ℂ))

theorem complexSandwich_eq (M:Matrix ι ι ℂ) (d:ι→ℝ) (z:ℂ) :
    complexSandwich M d z=complexDiagonalExp d z*M*complexDiagonalExp d (-z) := by
  ext i j
  simp only [complexDiagonalExp,Matrix.diagonal_mul,Matrix.mul_diagonal,complexSandwich,
    Complex.ofReal_sub]
  rw [show z*((d i:ℂ)-(d j:ℂ))=z*(d i:ℂ)+(-z)*(d j:ℂ) by ring,Complex.exp_add]
  ring

theorem complexDiagonal_inverse (d:ι→ℝ) (z:ℂ) :
    complexDiagonalExp d z*complexDiagonalExp d (-z)=1 := by
  rw [complexDiagonalExp,complexDiagonalExp,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,← Complex.exp_add,show z*(d i:ℂ)+(-z)*(d i:ℂ)=0 by ring,Complex.exp_zero,Matrix.one_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

theorem complexSandwich_zero (M:Matrix ι ι ℂ) (d:ι→ℝ) : complexSandwich M d 0=M := by
  ext i j
  simp [complexSandwich]

theorem complexDiagonal_imag_norm (d:ι→ℝ) (t:ℝ) (x:EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin (complexDiagonalExp d ((t:ℂ)*Complex.I)) x‖=‖x‖ := by
  have hh : ‖Matrix.toEuclideanLin (complexDiagonalExp d ((t:ℂ)*Complex.I)) x‖^2=‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.toLpLin_apply]
    change ‖(complexDiagonalExp d ((t:ℂ)*Complex.I)*ᵥWithLp.ofLp x) i‖^2=_
    rw [complexDiagonalExp,Matrix.mulVec_diagonal,norm_mul,Complex.norm_exp]
    have he : (((t:ℂ)*Complex.I)*(d i:ℂ)).re=0 := by simp [Complex.mul_re,Complex.mul_im]
    rw [he,Real.exp_zero,one_mul]
  exact le_antisymm (le_of_sq_le_sq hh.le (norm_nonneg _)) (le_of_sq_le_sq hh.ge (norm_nonneg _))

noncomputable def sandwichScalar (M:Matrix ι ι ℂ) (d:ι→ℝ)
    (a b:EuclideanSpace ℂ ι) (z:ℂ) : ℂ :=
  ∑ i,∑ j,star (a i)*M i j*b j*Complex.exp (z*((d i-d j:ℝ):ℂ))

theorem sandwichScalar_differentiable (M:Matrix ι ι ℂ) (d:ι→ℝ) (a b:EuclideanSpace ℂ ι) :
    Differentiable ℂ (sandwichScalar M d a b) := by
  unfold sandwichScalar
  fun_prop

theorem sandwichScalar_inner (M:Matrix ι ι ℂ) (d:ι→ℝ)
    (a b:EuclideanSpace ℂ ι) (z:ℂ) :
    sandwichScalar M d a b z=Inner.inner ℂ a (Matrix.toEuclideanLin (complexSandwich M d z) b) := by
  unfold sandwichScalar
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.toLpLin_apply]
  simp only [RCLike.inner_apply,starRingEnd_apply,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,complexSandwich,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  ring

end
end YangEvenCuts
