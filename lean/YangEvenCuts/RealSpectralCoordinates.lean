import YangEvenCuts.RealComplexification
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A real orthonormal eigenbasis transports the actual real
Hessian and diagonal group to matrices with identical Hilbert norms. -/
namespace YangEvenCuts
open scoped BigOperators Matrix InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

noncomputable def realCoord (b:OrthonormalBasis ι ℝ E) (T:E→ₗ[ℝ] E) :
    EuclideanSpace ℝ ι→ₗ[ℝ] EuclideanSpace ℝ ι :=
  b.repr.toLinearEquiv.toLinearMap.comp (T.comp b.repr.symm.toLinearEquiv.toLinearMap)

noncomputable def realMatrix (b:OrthonormalBasis ι ℝ E) (T:E→ₗ[ℝ] E) : Matrix ι ι ℝ :=
  Matrix.toEuclideanLin.symm (realCoord b T)

theorem realMatrix_apply (b:OrthonormalBasis ι ℝ E) (T:E→ₗ[ℝ] E) (x:EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (realMatrix b T) x=b.repr (T (b.repr.symm x)) := by
  rw [realMatrix,LinearEquiv.apply_symm_apply]
  rfl

theorem realMatrix_norm (b:OrthonormalBasis ι ℝ E) (T:E→ₗ[ℝ] E) (x:EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin (realMatrix b T) x‖=‖T (b.repr.symm x)‖ := by
  rw [realMatrix_apply,b.repr.norm_map]

theorem realMatrix_mul (b:OrthonormalBasis ι ℝ E) (T S:E→ₗ[ℝ] E) :
    realMatrix b (T*S)=realMatrix b T*realMatrix b S := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext; intro x
  simp only [realMatrix_apply,Matrix.toLpLin_mul_same,LinearMap.comp_apply,
    LinearIsometryEquiv.symm_apply_apply,mul_apply_eq_comp]

theorem realMatrix_diagonal (b:OrthonormalBasis ι ℝ E) (T:E→ₗ[ℝ] E) (d:ι→ℝ)
    (h:∀ i, T (b i)=d i • b i) : realMatrix b T=Matrix.diagonal d := by
  apply Matrix.toEuclideanLin.injective
  apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
  intro j
  rw [realMatrix_apply]
  have hb : b.repr.symm ((EuclideanSpace.basisFun ι ℝ).toBasis j)=b j := by
    apply b.repr.injective
    simp only [LinearIsometryEquiv.apply_symm_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
      OrthonormalBasis.repr_self]
  rw [hb,h,map_smul,OrthonormalBasis.repr_self]
  ext i
  rw [Matrix.toLpLin_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change _ = (Matrix.diagonal d *ᵥ WithLp.ofLp (EuclideanSpace.single j 1)) i
  rw [Matrix.mulVec_diagonal]
  simp [PiLp.smul_apply,PiLp.single_apply]
  split_ifs <;> simp_all

theorem realMatrix_simple_one (b:OrthonormalBasis ι ℝ E) (T:E→ₗ[ℝ] E) (x:E)
    (hx:∀ y:E, T y=y → ∃ a:ℝ,y=a • x)
    (v:EuclideanSpace ℝ ι) (hv:Matrix.toEuclideanLin (realMatrix b T) v=v) :
    ∃ a:ℝ,v=a • b.repr x := by
  rw [realMatrix_apply] at hv
  have hh := congrArg b.repr.symm hv
  rw [LinearIsometryEquiv.symm_apply_apply] at hh
  obtain ⟨a,he⟩ := hx (b.repr.symm v) hh
  refine ⟨a,?_⟩
  have h' := congrArg b.repr he
  rw [LinearIsometryEquiv.apply_symm_apply,map_smul] at h'
  exact h'

end
end YangEvenCuts
