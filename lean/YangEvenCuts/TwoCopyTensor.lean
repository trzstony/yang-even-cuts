import YangEvenCuts.ReusedHilbertFock
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Ordinary, not graded, tensor square.  Coordinate tensor products
of operators are the usual Kronecker product. -/
namespace YangEvenCuts
open scoped BigOperators Matrix Kronecker InnerProductSpace
section
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "E" => EuclideanSpace ℂ ι
local notation "F" => EuclideanSpace ℂ κ
local notation "T" => EuclideanSpace ℂ (ι×κ)

noncomputable def tensorVec (x:E) (y:F) : T :=
  WithLp.toLp 2 (fun p => x p.1*y p.2)

theorem tensorVec_norm_sq (x:E) (y:F) : ‖tensorVec x y‖^2=‖x‖^2*‖y‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,tensorVec,norm_mul,mul_pow]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

noncomputable def coordMatrix (A:E→ₗ[ℂ] E) : Matrix ι ι ℂ := Matrix.toEuclideanLin.symm A

theorem coordMatrix_apply (A:E→ₗ[ℂ] E) (x:E) : Matrix.toEuclideanLin (coordMatrix A) x=A x := by
  rw [coordMatrix,LinearEquiv.apply_symm_apply]

theorem coordMatrix_mul (A B:E→ₗ[ℂ] E) : coordMatrix (A*B)=coordMatrix A*coordMatrix B := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLpLin_mul_same,LinearMap.comp_apply,coordMatrix_apply,mul_apply_eq_comp]

theorem coordMatrix_zero : coordMatrix (0:E→ₗ[ℂ] E)=0 := by
  simp [coordMatrix]

theorem coordMatrix_one : coordMatrix (1:E→ₗ[ℂ] E)=1 := by
  apply Matrix.toEuclideanLin.injective
  simp [coordMatrix]
  rfl

theorem coordMatrix_smul (a:ℂ) (A:E→ₗ[ℂ] E) : coordMatrix (a • A)=a • coordMatrix A := by
  simp [coordMatrix]

theorem coordMatrix_star (A:E→ₗ[ℂ] E) : coordMatrix (star A)=(coordMatrix A)ᴴ := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,coordMatrix,LinearEquiv.apply_symm_apply,
    coordMatrix,LinearEquiv.apply_symm_apply,LinearMap.star_eq_adjoint]

noncomputable def tensorOp (A:E→ₗ[ℂ] E) (B:F→ₗ[ℂ] F) : T→ₗ[ℂ] T :=
  Matrix.toEuclideanLin (coordMatrix A ⊗ₖ coordMatrix B)

theorem tensorOp_mul (A C:E→ₗ[ℂ] E) (B D:F→ₗ[ℂ] F) :
    tensorOp (A*C) (B*D)=tensorOp A B*tensorOp C D := by
  unfold tensorOp
  rw [coordMatrix_mul,coordMatrix_mul,Matrix.mul_kronecker_mul]
  rw [Matrix.toLpLin_mul_same]
  rfl

theorem tensorOp_star (A:E→ₗ[ℂ] E) (B:F→ₗ[ℂ] F) :
    star (tensorOp A B)=tensorOp (star A) (star B) := by
  unfold tensorOp
  rw [coordMatrix_star,coordMatrix_star,LinearMap.star_eq_adjoint,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,Matrix.conjTranspose_kronecker]

theorem tensorOp_zero_left (B:F→ₗ[ℂ] F) : tensorOp (0:E→ₗ[ℂ] E) B=0 := by
  simp [tensorOp,coordMatrix_zero,Matrix.zero_kronecker]

theorem tensorOp_zero_right (A:E→ₗ[ℂ] E) : tensorOp A (0:F→ₗ[ℂ] F)=0 := by
  simp [tensorOp,coordMatrix_zero,Matrix.kronecker_zero]

theorem tensorOp_one : tensorOp (1:E→ₗ[ℂ] E) (1:F→ₗ[ℂ] F)=1 := by
  simp [tensorOp,coordMatrix_one,Matrix.one_kronecker_one]
  rfl

theorem tensorOp_smul_left (a:ℂ) (A:E→ₗ[ℂ] E) (B:F→ₗ[ℂ] F) :
    tensorOp (a • A) B=a • tensorOp A B := by
  simp [tensorOp,coordMatrix_smul,Matrix.smul_kronecker]

theorem tensorOp_smul_right (a:ℂ) (A:E→ₗ[ℂ] E) (B:F→ₗ[ℂ] F) :
    tensorOp A (a • B)=a • tensorOp A B := by
  simp [tensorOp,coordMatrix_smul,Matrix.kronecker_smul]

theorem tensorOp_tensorVec (A:E→ₗ[ℂ] E) (B:F→ₗ[ℂ] F) (x:E) (y:F) :
    tensorOp A B (tensorVec x y)=tensorVec (A x) (B y) := by
  ext i
  change ((coordMatrix A ⊗ₖ coordMatrix B)*ᵥ WithLp.ofLp (tensorVec x y)) i =
    (A x) i.1*(B y) i.2
  rw [← coordMatrix_apply A x,← coordMatrix_apply B y]
  simp only [Matrix.toLpLin_apply,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,tensorVec,
    Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun k j => coordMatrix A i.1 j * x.ofLp j * (coordMatrix B i.2 k * y.ofLp k))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end
end YangEvenCuts
