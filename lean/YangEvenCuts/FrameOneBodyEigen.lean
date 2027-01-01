import YangEvenCuts.FrameExteriorBasis
import YangEvenCuts.WickPhysicalDerivative

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}
variable {H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ}

noncomputable def hermitianFrame (hH:H.IsHermitian) : Frame (2*n) where
  vec i I:=hH.eigenvectorBasis i ((singletonEquiv (2*n)).symm I)
  orthonormal i j:=by
    have hh:Inner.inner ℂ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j)=if i=j then 1 else 0:= (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i j
    rw [PiLp.inner_apply] at hh
    unfold inner
    rw [←(singletonEquiv (2*n)).sum_comp]
    simpa only [singletonEquiv, Equiv.ofBijective_apply,Equiv.symm_apply_apply,RCLike.inner_apply,
      starRingEnd_apply,mul_comm] using hh

theorem hermitianFrame_coord (hH:H.IsHermitian) (i j:Fin (2*n)) :
    (hermitianFrame hH).vec i (singletonIndex j)=hH.eigenvectorBasis i j := by
  change hH.eigenvectorBasis i ((singletonEquiv (2*n)).symm (singletonEquiv (2*n) j))=_
  rw [Equiv.symm_apply_apply]

theorem hermitianFrame_eigen (hH:H.IsHermitian) (i t:Fin (2*n)) :
    ∑ j:Fin (2*n), H t j * (hermitianFrame hH).vec i (singletonIndex j)=
      (hH.eigenvalues i:ℂ)*(hermitianFrame hH).vec i (singletonIndex t) := by
  simp only [hermitianFrame_coord]
  have hh:=congrFun (hH.mulVec_eigenvectorBasis i) t
  exact hh

theorem wickComm_sum_right {d:ℕ} {ι:Type*} (B:WickOp d) (s:Finset ι) (X:ι→WickOp d) :
    wickComm B (∑ i∈s,X i)=∑ i∈s,wickComm B (X i) := by
  simp only [wickComm,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem wickComm_smul_right {d:ℕ} (B X:WickOp d) (c:ℂ) :
    wickComm B (c • X)=c • wickComm B X := by
  simp [wickComm,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem physicalOneBody_comm_frameCre (hH:H.IsHermitian) (i:Fin (2*n)) :
    wickComm (physicalOneBody H) (star (frameAnn (hermitianFrame hH) i)) =
     (hH.eigenvalues i:ℂ) • star (frameAnn (hermitianFrame hH) i) := by
  rw [frameAnn_star,wickComm_sum_right]
  simp only [Reused.star_ann,wickComm_smul_right,physicalOneBody_comm_cre,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul, mul_comm ((hermitianFrame hH).vec i (singletonIndex _) )]
  apply Finset.sum_congr rfl
  intro t _
  rw [hermitianFrame_eigen]

theorem physicalOneBody_vacuum (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) :
    physicalOneBody H (fockDelta ∅)=0 := by
  unfold physicalOneBody
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [LinearMap.smul_apply,mul_apply_eq_comp,fockDelta_ann]
  simp

theorem physicalOneBody_frameWord (hH:H.IsHermitian) (L:List (Fin (2*n))) :
    physicalOneBody H (frameWord (hermitianFrame hH) L)=
      ((L.map (fun i=>(hH.eigenvalues i:ℂ))).sum) • frameWord (hermitianFrame hH) L := by
  induction L with
  | nil=>rw [frameWord,physicalOneBody_vacuum]; simp
  | cons i L ih=>
    let B:=physicalOneBody H
    let X:=star (frameAnn (hermitianFrame hH) i)
    let x:=frameWord (hermitianFrame hH) L
    have h:=physicalOneBody_comm_frameCre hH i
    have he:B*X=X*B+(hH.eigenvalues i:ℂ) • X:=by
      change B*X-X*B=(hH.eigenvalues i:ℂ) • X at h
      exact eq_add_of_sub_eq' h
    rw [frameWord]
    change B (X x)=_
    rw [←mul_apply_eq_comp,he,LinearMap.add_apply,mul_apply_eq_comp,LinearMap.smul_apply]
    change X (physicalOneBody H (frameWord (hermitianFrame hH) L)) + _=_
    rw [ih,map_smul,List.map_cons,List.sum_cons,add_smul,add_comm]

end
end YangEvenCuts
