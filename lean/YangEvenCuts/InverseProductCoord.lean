import YangEvenCuts.InverseLocalTensor
import YangEvenCuts.InverseTensorSpectrum
import YangEvenCuts.InverseLocalFrame
namespace YangEvenCuts
open scoped BigOperators Matrix InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseProductEquiv (n:ℕ):Finset (Fin (2*n))≃(Fin n→Fin 4):=
  (inverseOccEquiv n).trans (Equiv.piCongrRight (fun _ :Fin n=>inverseLocalSetEquiv.symm))

theorem inverseProductEquiv_apply (S:Finset (Fin (2*n))) (i:Fin n):
    inverseLocalSet (inverseProductEquiv n S i)=inverseOcc S i:=by
  change inverseLocalSetEquiv (inverseLocalSetEquiv.symm (inverseOcc S i))=inverseOcc S i
  exact Equiv.apply_symm_apply _ _

noncomputable def inverseProductCoord (x:PlaneFock n):EuclideanSpace ℂ (Fin n→Fin 4):=
  WithLp.toLp 2 (fun k=>x ((inverseProductEquiv n).symm k))

theorem inverseProductCoord_apply (x:PlaneFock n) (S:Finset (Fin (2*n))):
    inverseProductCoord x (inverseProductEquiv n S)=x S:=by
  change x ((inverseProductEquiv n).symm (inverseProductEquiv n S))=x S
  rw [Equiv.symm_apply_apply]

theorem inverseProductCoord_norm (x:PlaneFock n):‖inverseProductCoord x‖=‖x‖:=by
  have hh:‖inverseProductCoord x‖^2=‖x‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Fintype.sum_equiv (inverseProductEquiv n).symm _ _
    intro k
    rfl
  exact le_antisymm (le_of_sq_le_sq hh.le (norm_nonneg _)) (le_of_sq_le_sq hh.ge (norm_nonneg _))

theorem inverseProductCoord_tensor (A B:ℝ) (p:Fin n→ℝ) (x:PlaneFock n):
    inverseProductCoord (wedgeFock (fockD (fun _=>A) (inversePairedProduct p)) (fockD (fun _=>B) x))=
      Matrix.toEuclideanLin (inverseTensorMatrix (fun i=>inverseLocalMatrix A B (p i))) (inverseProductCoord x):=by
  ext k
  obtain ⟨S,rfl⟩:=(inverseProductEquiv n).surjective k
  rw [inverseProductCoord_apply,inverseLocalTensor_coeff,Matrix.toLpLin_apply]
  change _=∑ T:Fin n→Fin 4, (∏ i:Fin n,inverseLocalMatrix A B (p i) (inverseProductEquiv n S i) (T i))*(inverseProductCoord x T)
  apply Fintype.sum_equiv (inverseProductEquiv n) _ _
  intro T
  rw [inverseProductCoord_apply]
  simp only [inverseLocalMatrix,inverseProductEquiv_apply]

theorem inverseProductCoord_scaled (A B g:ℝ) (hg:0<g) (p:Fin n→ℝ) (x:PlaneFock n):
    ‖wedgeFock (fockD (fun _=>A) (inversePairedProduct p)) (fockD (fun _=>B) x)‖/g^n=
      ‖Matrix.toEuclideanLin (inverseTensorMatrix (fun i=>((g:ℂ)⁻¹) • inverseLocalMatrix A B (p i))) (inverseProductCoord x)‖:=by
  let T:=inverseTensorMatrix (fun i=>inverseLocalMatrix A B (p i))
  have he:inverseTensorMatrix (fun i:Fin n=>((g:ℂ)⁻¹) • inverseLocalMatrix A B (p i))=
      ((g:ℂ)⁻¹)^n • T:=by
    ext S R
    simp only [inverseTensorMatrix,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rfl
  rw [he,map_smul,LinearMap.smul_apply,norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg,inv_pow]
  rw [←inverseProductCoord_tensor A B p x,inverseProductCoord_norm]
  ring

end YangEvenCuts
