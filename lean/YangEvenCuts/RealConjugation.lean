import YangEvenCuts.RealSpectralCoordinates
import YangEvenCuts.ComplexSpectralSandwich
import YangEvenCuts.ComplexificationGap

/-! Real-weight comparison yields the two-sided complex strip bound
after orthonormal-coordinate complexification. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem real_adjoint_bound (T:E→ₗ[ℝ] E) (C:ℝ) (hC:0≤C)
    (h:∀ x:E, ‖T x‖≤C*‖x‖) (x:E) : ‖T.adjoint x‖≤C*‖x‖ := by
  by_cases hx:T.adjoint x=0
  · rw [hx,norm_zero]; positivity
  have hpos := norm_pos_iff.mpr hx
  have he : ‖T.adjoint x‖^2=Inner.inner ℝ x (T (T.adjoint x)) := by
    rw [← LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
  have hh := real_inner_le_norm x (T (T.adjoint x))
  rw [← he] at hh
  have h' := hh.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [h']

theorem real_exponential_group (b:OrthonormalBasis ι ℝ E) (d:ι→ℝ)
    (P:ℝ→E→ₗ[ℝ] E) (hP:∀ u i, P u (b i)=Real.exp (u*d i) • b i) (u:ℝ) :
    P u*P (-u)=1 := by
  apply b.toBasis.ext
  intro i
  change P u (P (-u) (b i))=b i
  rw [hP,map_smul,hP,smul_smul,← Real.exp_add,show -u*d i+u*d i=0 by ring,Real.exp_zero,one_smul]

theorem real_weighted_conjugation (b:OrthonormalBasis ι ℝ E) (d:ι→ℝ)
    (P:ℝ→E→ₗ[ℝ] E) (hP:∀ u i, P u (b i)=Real.exp (u*d i) • b i)
    (hPs:∀ u,(P u).IsSymmetric) (S:E→ₗ[ℝ] E) (hS:S.IsSymmetric)
    (a C:ℝ) (ha:0≤a) (hC:0≤C)
    (h:∀ u∈Set.Icc 0 a,∀ x:E, ‖P u (S x)‖≤C*‖P u x‖)
    (u:ℝ) (hu:|u|≤a) (x:E) : ‖(P u*S*P (-u)) x‖≤C*‖x‖ := by
  have hpos (t:ℝ) (ht:t∈Set.Icc 0 a) (x:E) : ‖(P t*S*P (-t)) x‖≤C*‖x‖ := by
    change ‖P t (S (P (-t) x))‖≤_
    have hh := h t ht (P (-t) x)
    have he : P t (P (-t) x)=x := by
      have he := congrArg (fun T:E→ₗ[ℝ] E => T x) (real_exponential_group b d P hP t)
      exact he
    rw [he] at hh
    exact hh
  rcases le_total 0 u with h0|h0
  · exact hpos u ⟨h0,(le_abs_self _).trans hu⟩ x
  · have he : (P (-u)*S*P u).adjoint=P u*S*P (-u) := by
      change (((P (-u)).comp S).comp (P u)).adjoint=(P u).comp (S.comp (P (-u)))
      rw [LinearMap.adjoint_comp,LinearMap.adjoint_comp,(hPs u).adjoint_eq,hS.adjoint_eq,(hPs (-u)).adjoint_eq]
    rw [← he]
    apply real_adjoint_bound _ C hC
    intro y
    have hh := hpos (-u) ⟨by linarith,by simpa [abs_of_nonpos h0] using hu⟩ y
    simpa using hh

theorem complex_sandwich_real_coord_bound (b:OrthonormalBasis ι ℝ E) (d:ι→ℝ)
    (P:ℝ→E→ₗ[ℝ] E) (hP:∀ u i, P u (b i)=Real.exp (u*d i) • b i)
    (S:E→ₗ[ℝ] E) (C:ℝ) (hC:0≤C) (u:ℝ)
    (h:∀ x:E, ‖(P u*S*P (-u)) x‖≤C*‖x‖)
    (z:EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin (complexSandwich ((realMatrix b S).map Complex.ofReal) d u) z‖≤C*‖z‖ := by
  have hm : (realMatrix b (P u*S*P (-u))).map Complex.ofReal=
      complexSandwich ((realMatrix b S).map Complex.ofReal) d u := by
    rw [realMatrix_mul,realMatrix_mul,realMatrix_diagonal b (P u) _ (hP u),
      realMatrix_diagonal b (P (-u)) _ (hP (-u)),complexSandwich_eq]
    ext i j
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.map_apply,Complex.ofReal_mul,
      Complex.ofReal_exp,Complex.ofReal_neg,complexDiagonalExp]
  rw [← hm,← complexified]
  apply complexified_bound _ C hC
  intro v
  rw [realMatrix_norm]
  simpa using h (b.repr.symm v)

end
end YangEvenCuts
