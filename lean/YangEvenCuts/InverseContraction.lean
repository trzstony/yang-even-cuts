import YangEvenCuts.InverseToggleReturn
import YangEvenCuts.InverseDampNumeric
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {d:ℕ}

theorem inverseDiagonal_transfer_commute (b:ℝ) (i j:Fin (d+d)):
    Commute (fockD (fun _ :Fin (d+d)=>b)) (Reused.cre i*Reused.ann j):=by
  unfold Commute SemiconjBy
  rw [←mul_assoc,fockD_cre,smul_mul_assoc,mul_assoc,←mul_smul_comm,←fockD_ann (fun _ :Fin (d+d)=>b),mul_assoc]

theorem inverseDiagonal_rotation_commute (b:ℝ) (w:Fin d→ℝ) (s:Finset (Fin d)):
    Commute (fockD (fun _ :Fin (d+d)=>b)) (physicalRotationWeighted w s):=by
  induction s using Finset.induction_on with
  | empty=>
    have h:physicalRotationWeighted w (∅:Finset (Fin d))=1:=Finset.noncommProd_empty _ _
    rw [h]; exact Commute.one_right _
  | insert i s hi ih=>
    rw [physicalRotationWeighted,Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    apply Commute.mul_right _ ih
    apply commute_generalRotation
    · rw [physicalTransfer]; exact (inverseDiagonal_transfer_commute b (Fin.natAdd d i) (Fin.castAdd d i)).neg_right
    · rw [physicalTransfer_star]; exact (inverseDiagonal_transfer_commute b (Fin.castAdd d i) (Fin.natAdd d i)).neg_right

theorem inverseDamp_block (z:ℝ) (x y:Reused.Fk (Fin d)):
    inverseDamp z (blockTensor x y)=blockTensor (inverseDamp z x) (inverseDamp z y):=by
  unfold inverseDamp
  have h:(fun (_:Fin (d+d))=>Real.exp (-z/2))=blockWeights (fun (_:Fin d)=>Real.exp (-z/2)) (fun (_:Fin d)=>Real.exp (-z/2)):=by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [blockWeights,Fin.addCases_left,Fin.addCases_right]
  rw [h,blockTensor_weight]

theorem inverseReturn_displacement (x:Reused.Fk (Fin d)) (θ:ℝ):
    ‖blockTensor x x-majoranaRotation d θ (blockTensor x x)‖^2=
      2*(‖x‖^4-majoranaRotationReturn x θ):=by
  let v:=blockTensor x x
  let R:=majoranaRotation d θ
  have h:‖R v‖=‖v‖:=star_mul_one_norm _ (majoranaRotationProduct_unitary θ Finset.univ) v
  change ‖v-R v‖^2=2*(‖x‖^4-(⟪v,R v⟫_ℂ).re)
  rw [norm_sub_sq (𝕜:=ℂ),h,show ‖v‖^2=‖x‖^4 by unfold v; rw [blockTensor_norm_sq]; ring]
  change ‖x‖^4-2*(⟪v,R v⟫_ℂ).re+‖x‖^4=2*(‖x‖^4-(⟪v,R v⟫_ℂ).re)
  ring

theorem inverseReturn_contract (x:Reused.Fk (Fin d)) (θ z:ℝ) (hz:0≤z) (hθ:0<θ) (hθπ:θ≤Real.pi/2):
    ‖inverseDamp z x‖^4-majoranaRotationReturn (inverseDamp z x) θ≤‖x‖^4-majoranaRotationReturn x θ:=by
  let v:=blockTensor x x
  let R:=majoranaRotation d θ
  let D:=fockD (fun (_:Fin (d+d))=>Real.exp (-z/2))
  have hc:Commute D R:=by
    change Commute D (commutingProduct _ _ _)
    rw [←majoranaRotationProduct_univ θ hθ hθπ]
    exact inverseDiagonal_rotation_commute _ _ _
  have he:D v=blockTensor (inverseDamp z x) (inverseDamp z x):=inverseDamp_block z x x
  have h:=inverseDamp_contract z hz (v-R v)
  change ‖D (v-R v)‖≤‖v-R v‖ at h
  rw [map_sub,←mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,he] at h
  have hh:=pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖blockTensor (inverseDamp z x) (inverseDamp z x)-majoranaRotation d θ (blockTensor (inverseDamp z x) (inverseDamp z x))‖^2≤‖blockTensor x x-majoranaRotation d θ (blockTensor x x)‖^2 at hh
  rw [inverseReturn_displacement,inverseReturn_displacement] at hh
  linarith
end YangEvenCuts
