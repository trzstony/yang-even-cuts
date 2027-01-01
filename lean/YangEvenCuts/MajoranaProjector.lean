import YangEvenCuts.MajoranaBasis
import YangEvenCuts.MajoranaMoments

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
section
variable {d:ℕ}

noncomputable def fockProjector (x:Reused.Fk (Fin d)) : MajoranaMatrix d :=
  Matrix.vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp x))

theorem trace_fockProjector_action (A:MajoranaOp d) (x:Reused.Fk (Fin d)) :
    Matrix.trace (coordMatrix A*fockProjector x)=⟪x,A x⟫_ℂ := by
  rw [fockProjector,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,PiLp.inner_apply]
  have he:coordMatrix A *ᵥ WithLp.ofLp x=WithLp.ofLp (A x):=by
    exact congrArg WithLp.ofLp (coordMatrix_apply A x)
  rw [he]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro S _
  simp [RCLike.inner_apply]

theorem trace_fockProjector_pair (x y:Reused.Fk (Fin d)) :
    Matrix.trace (fockProjector x*fockProjector y)=(‖⟪x,y⟫_ℂ‖^2:ℂ) := by
  rw [fockProjector,fockProjector,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec]
  have hxy:star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp y=⟪x,y⟫_ℂ:=by
    rw [PiLp.inner_apply]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro S _
    simp [RCLike.inner_apply,mul_comm]
  have hyx:WithLp.ofLp x ⬝ᵥ star (WithLp.ofLp y)=star (⟪x,y⟫_ℂ):=by
    rw [PiLp.inner_apply,star_sum]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro S _
    simp [RCLike.inner_apply,star_mul,mul_comm]
  rw [hxy]
  have he:WithLp.ofLp x ⬝ᵥ (⟪x,y⟫_ℂ • star (WithLp.ofLp y))=
    ⟪x,y⟫_ℂ*(WithLp.ofLp x ⬝ᵥ star (WithLp.ofLp y)):=by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    simp [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [he,hyx]
  change ⟪x,y⟫_ℂ*(starRingEnd ℂ) (⟪x,y⟫_ℂ)=_
  rw [Complex.mul_conj']

theorem majoranaProjector_coeff (x:Reused.Fk (Fin d)) (S:Finset (Fin (d+d))) :
    majoranaCoeffTrace S (fockProjector x)=star (⟪x,majoranaMonomial S x⟫_ℂ) := by
  rw [majoranaCoeffTrace_apply,majoranaMatrix,← coordMatrix_star,trace_fockProjector_action]
  change _ = (starRingEnd ℂ) (⟪x,majoranaMonomial S x⟫_ℂ)
  rw [inner_conj_symm,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]

theorem majoranaProjector_overlap (x y:Reused.Fk (Fin d)) :
    (‖⟪x,y⟫_ℂ‖^2:ℂ)=
      ((2:ℂ)^d)⁻¹ * ∑ S:Finset (Fin (d+d)),star (⟪x,majoranaMonomial S x⟫_ℂ)*⟪y,majoranaMonomial S y⟫_ℂ := by
  rw [← trace_fockProjector_pair]
  nth_rw 1 [majoranaMatrix_expansion (fockProjector x)]
  rw [Finset.sum_mul,Matrix.trace_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [smul_mul_assoc,Matrix.trace_smul,majoranaProjector_coeff,majoranaMatrix,trace_fockProjector_action]
  simp [smul_eq_mul,mul_assoc]

end
end YangEvenCuts
