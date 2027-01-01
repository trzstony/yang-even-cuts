import YangEvenCuts.RealComplexification
import YangEvenCuts.PerturbedEigenline

/-! Transfer real symmetry and the real orthogonal-complement
quadratic gap to the complexified matrix, without changing constants. -/
namespace YangEvenCuts
open scoped InnerProductSpace BigOperators Matrix
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem real_inner_complex_parts (x y:EuclideanSpace ℂ ι) :
    (Inner.inner ℂ x y).re=
      ⟪realPartVec x,realPartVec y⟫_ℝ+⟪imagPartVec x,imagPartVec y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp [RCLike.inner_apply,realPartVec,imagPartVec,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]

theorem imag_inner_complex_parts (x y:EuclideanSpace ℂ ι) :
    (Inner.inner ℂ x y).im=
      ⟪realPartVec x,imagPartVec y⟫_ℝ-⟪imagPartVec x,realPartVec y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,Complex.im_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp [RCLike.inner_apply,realPartVec,imagPartVec,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem complexified_symmetric (M:Matrix ι ι ℝ) (h:(Matrix.toEuclideanLin M).IsSymmetric) :
    (complexified M).IsSymmetric := by
  intro x y
  apply Complex.ext
  · rw [real_inner_complex_parts,real_inner_complex_parts,re_complexified,re_complexified,
      im_complexified,im_complexified,h,h]
  · rw [imag_inner_complex_parts,imag_inner_complex_parts,re_complexified,re_complexified,
      im_complexified,im_complexified,h,h]

theorem complexOfRealVec_norm (x:EuclideanSpace ℝ ι) : ‖complexOfRealVec x‖=‖x‖ := by
  have hh : ‖complexOfRealVec x‖^2=‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl; intro i _
    simp [complexOfRealVec]
  exact le_antisymm (le_of_sq_le_sq hh.le (norm_nonneg _)) (le_of_sq_le_sq hh.ge (norm_nonneg _))

theorem complexified_gap (M:Matrix ι ι ℝ) (ξ:EuclideanSpace ℝ ι)
    (hgap:∀ x:EuclideanSpace ℝ ι, ⟪ξ,x⟫_ℝ=0 → ⟪x,Matrix.toEuclideanLin M x⟫_ℝ≤‖x‖^2/2)
    (z:EuclideanSpace ℂ ι) (hz:Inner.inner ℂ (complexOfRealVec ξ) z=0) :
    (Inner.inner ℂ z (complexified M z)).re≤‖z‖^2/2 := by
  have hre : realPartVec (complexOfRealVec ξ)=ξ := by ext i; simp [realPartVec,complexOfRealVec]
  have him : imagPartVec (complexOfRealVec ξ)=0 := by ext i; simp [imagPartVec,complexOfRealVec]
  have h₁ := congrArg Complex.re hz
  have h₂ := congrArg Complex.im hz
  rw [real_inner_complex_parts,hre,him,inner_zero_left,add_zero,Complex.zero_re] at h₁
  rw [imag_inner_complex_parts,hre,him,inner_zero_left,sub_zero,Complex.zero_im] at h₂
  rw [real_inner_complex_parts,re_complexified,im_complexified,complexified_split_norm]
  linarith [hgap _ h₁,hgap _ h₂]

end
end YangEvenCuts
