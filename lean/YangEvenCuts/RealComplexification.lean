import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Hilbert complexification in real orthonormal coordinates.
The real and imaginary parts of every vector satisfy the same real
matrix identities, including norm bounds and eigenspace simplicity. -/
namespace YangEvenCuts
open scoped BigOperators Matrix
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

noncomputable def realPartVec (x:EuclideanSpace ℂ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => (x i).re
noncomputable def imagPartVec (x:EuclideanSpace ℂ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => (x i).im
noncomputable def complexOfRealVec (x:EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (x i:ℂ)

noncomputable def complexified (M:Matrix ι ι ℝ) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanLin (M.map Complex.ofReal)

theorem re_complexified (M:Matrix ι ι ℝ) (x:EuclideanSpace ℂ ι) :
    realPartVec (complexified M x)=Matrix.toEuclideanLin M (realPartVec x) := by
  ext i
  simp only [complexified,Matrix.toLpLin_apply,realPartVec,WithLp.ofLp_toLp,Matrix.mulVec, dotProduct,Complex.re_sum,Matrix.map_apply,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem im_complexified (M:Matrix ι ι ℝ) (x:EuclideanSpace ℂ ι) :
    imagPartVec (complexified M x)=Matrix.toEuclideanLin M (imagPartVec x) := by
  ext i
  simp only [complexified,Matrix.toLpLin_apply,imagPartVec,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,Complex.im_sum,Matrix.map_apply,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem complexified_split_norm (x:EuclideanSpace ℂ ι) :
    ‖x‖^2=‖realPartVec x‖^2+‖imagPartVec x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [realPartVec,imagPartVec,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem complexified_bound (M:Matrix ι ι ℝ) (C:ℝ) (hC:0≤C)
    (h:∀ x:EuclideanSpace ℝ ι, ‖Matrix.toEuclideanLin M x‖≤C*‖x‖)
    (z:EuclideanSpace ℂ ι) :
    ‖complexified M z‖≤C*‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [complexified_split_norm (complexified M z),re_complexified,im_complexified,mul_pow,
    complexified_split_norm z]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h (realPartVec z)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h (imagPartVec z)) 2
  rw [mul_pow] at h1 h2
  nlinarith only [h1,h2]

theorem complexified_real_eigenvector (M:Matrix ι ι ℝ) (x:EuclideanSpace ℝ ι) (a:ℝ)
    (h:Matrix.toEuclideanLin M x=a • x) :
    complexified M (complexOfRealVec x)=(a:ℂ) • complexOfRealVec x := by
  ext i
  have hi := congrArg (fun z:EuclideanSpace ℝ ι => z i) h
  simp only [Matrix.toLpLin_apply,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,PiLp.smul_apply,smul_eq_mul] at hi
  simp only [complexified,Matrix.toLpLin_apply,complexOfRealVec,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,
    Matrix.map_apply,PiLp.smul_apply,smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_sum]
  exact congrArg Complex.ofReal hi

theorem complexified_simple_one (M:Matrix ι ι ℝ) (x:EuclideanSpace ℝ ι)
    (h:∀ y:EuclideanSpace ℝ ι, Matrix.toEuclideanLin M y=y → ∃ a:ℝ,y=a • x)
    (z:EuclideanSpace ℂ ι) (hz:complexified M z=z) :
    ∃ c:ℂ,z=c • complexOfRealVec x := by
  have hr := re_complexified M z
  have hi := im_complexified M z
  rw [hz] at hr hi
  obtain ⟨a,ha⟩ := h (realPartVec z) hr.symm
  obtain ⟨b,hb⟩ := h (imagPartVec z) hi.symm
  refine ⟨(a:ℂ)+Complex.I*(b:ℂ),?_⟩
  ext i
  have ha' := congrArg (fun y:EuclideanSpace ℝ ι => y i) ha
  have hb' := congrArg (fun y:EuclideanSpace ℝ ι => y i) hb
  change (z i).re=a*x i at ha'
  change (z i).im=b*x i at hb'
  apply Complex.ext
  · change (z i).re=(((a:ℂ)+Complex.I*(b:ℂ))*(x i:ℂ)).re
    rw [ha']; simp [Complex.mul_re]
  · change (z i).im=(((a:ℂ)+Complex.I*(b:ℂ))*(x i:ℂ)).im
    rw [hb']; simp [Complex.mul_im]

end
end YangEvenCuts
