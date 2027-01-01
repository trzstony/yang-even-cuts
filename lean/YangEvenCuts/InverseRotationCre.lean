import YangEvenCuts.MajoranaMixing
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}
theorem inverseRotation_right_pullback (θ:ℝ) (j:Fin (d+d)) :
    star (majoranaRotation d θ)*majorana (d+d) (doubledLabelRight j)*majoranaRotation d θ =
       (Real.cos θ:ℂ) • majorana (d+d) (doubledLabelRight j) -
       (Real.sin θ:ℂ) • majorana (d+d) (doubledLabelLeft j) := by
  let s:Finset (Fin (d+d)):=Finset.univ.erase j
  have hs:j∉s:=Finset.notMem_erase _ _
  have hu:insert j s=Finset.univ:=Finset.insert_erase (Finset.mem_univ j)
  let B:=commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s
  let A:=majoranaRotationFactor θ j
  let L:=majorana (d+d) (doubledLabelLeft j)
  let R:=majorana (d+d) (doubledLabelRight j)
  have hb:star B*B=1:=majoranaRotationProduct_unitary θ s
  have hc:Commute B ((Real.cos θ:ℂ) • R-(Real.sin θ:ℂ) • L):=
    ((majoranaRotationProduct_commute_right θ s j hs).smul_right _).sub_right
      ((majoranaRotationProduct_commute_left θ s j hs).smul_right _)
  unfold majoranaRotation
  rw [← hu,commutingProduct_insert _ _ _ _ hs,star_mul]
  change star B*star A*R*(A*B)=_
  calc
    _ = star B*(star A*R*A)*B:=by noncomm_ring
    _ = star B*((Real.cos θ:ℂ) • R-(Real.sin θ:ℂ) • L)*B:=by rw [show star A*R*A=_ from majoranaRotationFactor_right_pullback θ j]
    _ = (star B*B)*((Real.cos θ:ℂ) • R-(Real.sin θ:ℂ) • L):=by rw [mul_assoc,hc.symm.eq,← mul_assoc]
    _ = _:=by rw [hb,one_mul]

theorem inverseCre_majoranas (i:Fin d):
    Reused.cre i=(1/2:ℂ) • (majorana d (Fin.castAdd d i)-Complex.I • majorana d (Fin.natAdd d i)):=by
  rw [majorana_left,majorana_right,majoranaPlus,majoranaMinus,Reused.star_ann,smul_smul,Complex.I_mul_I,neg_one_smul]
  module

theorem inverseRotation_cre_left (θ:ℝ) (i:Fin d):
    star (majoranaRotation d θ)*Reused.cre (Fin.castAdd d i)*majoranaRotation d θ=
     (Real.cos θ:ℂ) • Reused.cre (Fin.castAdd d i)+(Real.sin θ:ℂ) • Reused.cre (Fin.natAdd d i):=by
  have hp:=majoranaRotation_left_pullback θ (Fin.castAdd d i)
  have hm:=majoranaRotation_left_pullback θ (Fin.natAdd d i)
  simp only [doubledLabelLeft,doubledLabelRight,Fin.addCases_left,Fin.addCases_right] at hp hm
  rw [inverseCre_majoranas (Fin.castAdd d i),mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hp,hm]
  rw [inverseCre_majoranas (Fin.natAdd d i)]
  module

theorem inverseRotation_cre_right (θ:ℝ) (i:Fin d):
    star (majoranaRotation d θ)*Reused.cre (Fin.natAdd d i)*majoranaRotation d θ=
     (Real.cos θ:ℂ) • Reused.cre (Fin.natAdd d i)-(Real.sin θ:ℂ) • Reused.cre (Fin.castAdd d i):=by
  have hp:=inverseRotation_right_pullback θ (Fin.castAdd d i)
  have hm:=inverseRotation_right_pullback θ (Fin.natAdd d i)
  simp only [doubledLabelLeft,doubledLabelRight,Fin.addCases_left,Fin.addCases_right] at hp hm
  rw [inverseCre_majoranas (Fin.natAdd d i),mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hp,hm]
  rw [inverseCre_majoranas (Fin.castAdd d i)]
  module

theorem inverseRotation_conj_mul (θ:ℝ) (A B:MajoranaOp (d+d)):
    star (majoranaRotation d θ)*(A*B)*majoranaRotation d θ=
      (star (majoranaRotation d θ)*A*majoranaRotation d θ)*(star (majoranaRotation d θ)*B*majoranaRotation d θ):=by
  let R:=majoranaRotation d θ
  have h:R*star R=1:=majoranaRotationProduct_unitary_right θ _
  change star R*(A*B)*R=(star R*A*R)*(star R*B*R)
  symm
  calc
    _ = star R*A*(R*star R)*B*R:=by noncomm_ring
    _ = _:=by rw [h,mul_one]; noncomm_ring

theorem inverseRotation_pair_sum (θ:ℝ) (i j:Fin d):
    Commute (Reused.cre (Fin.castAdd d i)*Reused.cre (Fin.castAdd d j)+
      Reused.cre (Fin.natAdd d i)*Reused.cre (Fin.natAdd d j)) (majoranaRotation d θ):=by
  let R:=majoranaRotation d θ
  let A:=Reused.cre (Fin.castAdd d i)*Reused.cre (Fin.castAdd d j)+Reused.cre (Fin.natAdd d i)*Reused.cre (Fin.natAdd d j)
  have h:R*star R=1:=majoranaRotationProduct_unitary_right θ _
  have he:star R*A*R=A:=by
    unfold A
    rw [mul_add,add_mul,inverseRotation_conj_mul,inverseRotation_conj_mul,inverseRotation_cre_left,inverseRotation_cre_left,inverseRotation_cre_right,inverseRotation_cre_right]
    simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul]
    have hcs:(Real.cos θ:ℂ)*(Real.cos θ:ℂ)+(Real.sin θ:ℂ)*(Real.sin θ:ℂ)=1:=by
      exact_mod_cast (show Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1 by nlinarith [Real.sin_sq_add_cos_sq θ])
    rw [show (Real.sin θ:ℂ)*(Real.sin θ:ℂ)=1-(Real.cos θ:ℂ)*(Real.cos θ:ℂ) by linear_combination hcs]
    module
  change A*R=R*A
  calc
    _ = (R*star R)*(A*R):=by rw [h,one_mul]
    _ = R*(star R*A*R):=by noncomm_ring
    _ = _:=by rw [he]

end YangEvenCuts
