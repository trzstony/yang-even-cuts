import YangEvenCuts.InverseTensorMap
import YangEvenCuts.InverseRotationCre
import YangEvenCuts.InverseOrbitParity
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n d:ℕ}

theorem inverseMode_parity_commute (e:Frame (2*n)) (x:PlaneFock n):
    frameExteriorMap e (fockParity (2*n) x)=fockParity (2*n) (frameExteriorMap e x):=by
  ext S
  rw [fockParity,fockD_apply,fockWeight_const,frameExteriorMap_apply,frameExteriorMap_apply,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  simp only [PiLp.smul_apply,fockD_apply,fockWeight_const]
  by_cases h:S.card=T.card
  · rw [h]; ring
  · have hz:=frameWord_grade e (T.sort (·≤·)) S (by rwa [Finset.length_sort])
    rw [hz]
    simp

noncomputable def inverseModeDouble (e:Frame (2*n)):MajoranaOp ((2*n)+(2*n)):=
  inverseTensorMap (frameExteriorMap e) (frameExteriorMap e)

noncomputable def inverseModeCreL (e:Frame (2*n)) (i:Fin (2*n)):MajoranaOp ((2*n)+(2*n)):=
  ∑ j, e.vec i (singletonIndex j) • Reused.cre (Fin.castAdd (2*n) j)

noncomputable def inverseModeCreR (e:Frame (2*n)) (i:Fin (2*n)):MajoranaOp ((2*n)+(2*n)):=
  ∑ j, e.vec i (singletonIndex j) • Reused.cre (Fin.natAdd (2*n) j)

theorem inverseModeDouble_left (e:Frame (2*n)) (i:Fin (2*n)):
    inverseModeDouble e * Reused.cre (Fin.castAdd (2*n) i)=inverseModeCreL e i*inverseModeDouble e:=by
  apply inverseTensorMap_ext
  intro x y
  simp only [inverseModeDouble,inverseModeCreL,mul_apply_eq_comp,inverseTensorMap_block,blockTensor_cre_left,frameExteriorMap_cre,frameAnn_star,Reused.star_ann,
    LinearMap.sum_apply,LinearMap.smul_apply,inverseBlock_sum_left,blockTensor_smul_left']

theorem inverseModeDouble_right (e:Frame (2*n)) (i:Fin (2*n)):
    inverseModeDouble e * Reused.cre (Fin.natAdd (2*n) i)=inverseModeCreR e i*inverseModeDouble e:=by
  apply inverseTensorMap_ext
  intro x y
  simp only [inverseModeDouble,inverseModeCreR,mul_apply_eq_comp,inverseTensorMap_block,blockTensor_cre_right,inverseMode_parity_commute,frameExteriorMap_cre,frameAnn_star,Reused.star_ann,
    LinearMap.sum_apply,LinearMap.smul_apply,inverseBlock_sum_right,blockTensor_smul_right']

theorem inverseRotation_vacuum (θ:ℝ) (hθ:0<θ) (hπ:θ≤Real.pi/2):
    majoranaRotation d θ (fockDelta ∅)=fockDelta ∅:=by
  unfold majoranaRotation
  rw [←majoranaRotationProduct_univ θ hθ hπ]
  have H:∀ (s:Finset (Fin d)),physicalRotationWeighted (fun _=>Real.cos θ/Real.sin θ) s (fockDelta ∅)=fockDelta ∅:=by
    intro s
    induction s using Finset.induction_on with
    | empty=>
      have h:physicalRotationWeighted (fun (_:Fin d)=>Real.cos θ/Real.sin θ) ∅=1:=Finset.noncommProd_empty _ _
      rw [h,one_apply_eq_self]
    | insert i s hi ih=>
      have h:physicalRotationWeighted (fun (_:Fin d)=>Real.cos θ/Real.sin θ) (insert i s)=
        generalRotation (physicalTransfer i) ((Real.cos θ/Real.sin θ)/dilationG (Real.cos θ/Real.sin θ)) (dilationG (Real.cos θ/Real.sin θ))⁻¹*
          physicalRotationWeighted (fun (_:Fin d)=>Real.cos θ/Real.sin θ) s:=by
        unfold physicalRotationWeighted
        exact Finset.noncommProd_insert_of_notMem _ _ _ _ hi
      rw [h,mul_apply_eq_comp,ih]
      have hC:physicalTransfer i (fockDelta ∅)=0:=by simp [physicalTransfer,mul_apply_eq_comp,fockDelta_ann]
      have hS:star (physicalTransfer i) (fockDelta ∅)=0:=by simp [physicalTransfer_star,mul_apply_eq_comp,fockDelta_ann]
      simp [generalRotation,LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,hC,hS]
  exact H _

theorem inverseModeDouble_vacuum (e:Frame (2*n)):
    inverseModeDouble e (fockDelta ∅)=fockDelta ∅:=by
  have he:blockTensor (fockDelta (∅:Finset (Fin (2*n)))) (fockDelta (∅:Finset (Fin (2*n))))=fockDelta ∅:=by rw [inverseBlock_delta]; simp [blockUnion]
  rw [←he,inverseModeDouble,inverseTensorMap_block,frameExteriorMap_vacuum]

end YangEvenCuts
