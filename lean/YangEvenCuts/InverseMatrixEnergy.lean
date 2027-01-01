import YangEvenCuts.InverseProductCoord
namespace YangEvenCuts
open scoped BigOperators Matrix InnerProductSpace
set_option maxHeartbeats 500000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem inverseMatrix_adjoint_mul (M:Matrix ι ι ℂ):
    star (Matrix.toEuclideanLin M)*Matrix.toEuclideanLin M=Matrix.toEuclideanLin (M.conjTranspose*M):=by
  rw [Matrix.toLpLin_mul_same,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.star_eq_adjoint]
  rfl

theorem inverseMatrix_unitary_norm (U:Matrix ι ι ℂ) (hU:U.conjTranspose*U=1) (x:EuclideanSpace ℂ ι):
    ‖Matrix.toEuclideanLin U x‖=‖x‖:=by
  have hh:star (Matrix.toEuclideanLin U)*Matrix.toEuclideanLin U=1:=by
    rw [inverseMatrix_adjoint_mul,hU,Matrix.toLpLin_one]
    rfl
  have he:‖Matrix.toEuclideanLin U x‖^2=‖x‖^2:=by
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←inner_self_eq_norm_sq (𝕜:=ℂ)]
    rw [←LinearMap.adjoint_inner_right,←LinearMap.star_eq_adjoint,←mul_apply_eq_comp,hh,one_apply_eq_self]
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _)) (le_of_sq_le_sq he.ge (norm_nonneg _))

theorem inverseMatrix_diag_energy (M U:Matrix ι ι ℂ) (v:ι→ℝ) (hU:U.conjTranspose*U=1)
    (hD:U.conjTranspose*(M.conjTranspose*M)*U=Matrix.diagonal (fun i=>(v i:ℂ))) (x:EuclideanSpace ℂ ι):
    let y:=Matrix.toEuclideanLin U.conjTranspose x
    ‖y‖=‖x‖ ∧ Matrix.toEuclideanLin U y=x ∧
      ‖Matrix.toEuclideanLin M x‖^2=∑ i:ι,v i*‖y i‖^2:=by
  let y:=Matrix.toEuclideanLin U.conjTranspose x
  have hU':U*U.conjTranspose=1:=mul_eq_one_comm.mp hU
  have hy:Matrix.toEuclideanLin U y=x:=by
    change Matrix.toEuclideanLin U (Matrix.toEuclideanLin U.conjTranspose x)=x
    rw [←LinearMap.comp_apply,←Matrix.toLpLin_mul_same,hU',Matrix.toLpLin_one,LinearMap.id_apply]
  have hyn:‖y‖=‖x‖:=inverseMatrix_unitary_norm U.conjTranspose (by rw [Matrix.conjTranspose_conjTranspose,hU']) x
  refine ⟨hyn,hy,?_⟩
  change ‖Matrix.toEuclideanLin M x‖^2=∑ i:ι,v i*‖y i‖^2
  have H:star (Matrix.toEuclideanLin U)*star (Matrix.toEuclideanLin M)*Matrix.toEuclideanLin M*Matrix.toEuclideanLin U=
    Matrix.toEuclideanLin (Matrix.diagonal (fun i=>(v i:ℂ))):=by
    rw [mul_assoc (star (Matrix.toEuclideanLin U)),inverseMatrix_adjoint_mul,LinearMap.star_eq_adjoint,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hh:=congrArg (fun A:Matrix ι ι ℂ=>Matrix.toEuclideanLin A) hD
    rw [Matrix.toLpLin_mul_same,Matrix.toLpLin_mul_same] at hh
    exact hh
  calc
    _=(⟪y,Matrix.toEuclideanLin (Matrix.diagonal (fun i=>(v i:ℂ))) y⟫_ℂ).re:=by
      rw [←H,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right,hy]
      exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
    _=_:=by
      rw [PiLp.inner_apply,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.toLpLin_apply]
      change ((⟪y i,(Matrix.diagonal (fun i=>(v i:ℂ))).mulVec (WithLp.ofLp y) i⟫_ℂ)).re=_
      rw [Matrix.mulVec_diagonal]
      simp only [RCLike.inner_apply]
      rw [show (v i:ℂ)*y i*(starRingEnd ℂ) (y i)=(v i:ℂ)*((starRingEnd ℂ) (y i)*y i) by ring]
      rw [Complex.conj_mul']
      rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]

end YangEvenCuts
