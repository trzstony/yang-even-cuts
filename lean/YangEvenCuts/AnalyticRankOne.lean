import YangEvenCuts.AnalyticSandwichBound
import YangEvenCuts.PerturbedEigenline

/-! Apply the verified small-disc estimate to the right and left
eigenvectors of the actual complex spectral sandwich. -/
namespace YangEvenCuts
open scoped BigOperators Matrix InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_exp_real_adjoint (d:ι→ℝ) (u:ℝ) :
    star (Matrix.toEuclideanLin (complexDiagonalExp d (u:ℂ)))=
      Matrix.toEuclideanLin (complexDiagonalExp d (u:ℂ)) := by
  rw [LinearMap.star_eq_adjoint,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  ext i j
  by_cases h:i=j
  · subst j
    rw [Matrix.conjTranspose_apply,complexDiagonalExp,Matrix.diagonal_apply_eq]
    change star (Complex.exp ((u:ℂ)*(d i:ℂ)))=Complex.exp ((u:ℂ)*(d i:ℂ))
    rw [← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.star_def,Complex.conj_ofReal]
  · rw [Matrix.conjTranspose_apply,complexDiagonalExp,Matrix.diagonal_apply_ne _ (Ne.symm h),Matrix.diagonal_apply_ne _ h,star_zero]

theorem diagonal_inverse_linear (d:ι→ℝ) (z:ℂ) :
    Matrix.toEuclideanLin (complexDiagonalExp d z)*Matrix.toEuclideanLin (complexDiagonalExp d (-z))=1 := by
  have he := congrArg (fun M:Matrix ι ι ℂ => Matrix.toEuclideanLin M) (complexDiagonal_inverse d z)
  rw [Matrix.toLpLin_mul_same,Matrix.toLpLin_one] at he
  exact he

theorem complexSandwich_real_product (M:Matrix ι ι ℂ) (d:ι→ℝ) (u:ℝ) :
    Matrix.toEuclideanLin (complexSandwich M d u)=
      Matrix.toEuclideanLin (complexDiagonalExp d u)*Matrix.toEuclideanLin M*
        Matrix.toEuclideanLin (complexDiagonalExp d (-u)) := by
  rw [complexSandwich_eq,Matrix.toLpLin_mul_same,Matrix.toLpLin_mul_same]
  rfl

theorem rank_projection_exp_product (M:Matrix ι ι ℂ) (d:ι→ℝ) (a C:ℝ)
    (ha:0<a) (hC:1≤C) (ξ:EuclideanSpace ℂ ι) (hξ:‖ξ‖=1)
    (hS:(Matrix.toEuclideanLin M).IsSymmetric) (htop:Matrix.toEuclideanLin M ξ=ξ)
    (hgap:∀ x:EuclideanSpace ℂ ι, Inner.inner ℂ ξ x=0 →
      (Inner.inner ℂ x (Matrix.toEuclideanLin M x)).re≤‖x‖^2/2)
    (h:∀ r:ℝ, |r|≤a → ∀ x:EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanLin (complexSandwich M d r) x‖≤C*‖x‖)
    (h0:∀ x:EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin M x‖≤‖x‖)
    (u:ℝ) (hu:|u|≤narrowRadius a C/(16*Real.exp 1)) :
    ‖Matrix.toEuclideanLin (complexDiagonalExp d u) ξ‖*
      ‖Matrix.toEuclideanLin (complexDiagonalExp d (-u)) ξ‖≤2 := by
  let S := Matrix.toEuclideanLin M
  let A := Matrix.toEuclideanLin (complexSandwich M d u)
  let P := Matrix.toEuclideanLin (complexDiagonalExp d u)
  let Q := Matrix.toEuclideanLin (complexDiagonalExp d (-u))
  have hpq:P*Q=1 := diagonal_inverse_linear d (u:ℂ)
  have hqp:Q*P=1 := by simpa using diagonal_inverse_linear d (-(u:ℂ))
  have he:A=P*S*Q := complexSandwich_real_product M d u
  have hp:star P=P := diagonal_exp_real_adjoint d u
  have hq:star Q=Q := diagonal_exp_real_adjoint d (-u)
  have hs:star S=S := by rw [LinearMap.star_eq_adjoint,LinearMap.IsSymmetric.adjoint_eq hS]
  have hv:A (P ξ)=P ξ := by
    have hh := show Q (P ξ)=ξ by rw [← mul_apply_eq_comp,hqp,one_apply_eq_self]
    rw [he,mul_apply_eq_comp,mul_apply_eq_comp,hh]
    exact congrArg P htop
  have hw:star A (Q ξ)=Q ξ := by
    have hh := show P (Q ξ)=ξ by rw [← mul_apply_eq_comp,hpq,one_apply_eq_self]
    rw [he,star_mul,star_mul,hp,hq,hs,mul_apply_eq_comp,mul_apply_eq_comp,hh]
    exact congrArg Q htop
  have hpair:Inner.inner ℂ (Q ξ) (P ξ)=1 := by
    rw [← hq,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,← mul_apply_eq_comp,hqp,one_apply_eq_self,
      inner_self_eq_norm_sq_to_K,hξ]
    norm_num
  have hpert (x:EuclideanSpace ℂ ι) : ‖(A-S) x‖≤‖x‖/8 :=
    sandwich_operator_perturb M d a C ha hC h h0 u (by simpa [Complex.norm_real,Real.norm_eq_abs] using hu) x
  exact perturbed_top_projection S A ξ (P ξ) (Q ξ) hξ hS htop hgap hpert hv hw hpair

end
end YangEvenCuts
