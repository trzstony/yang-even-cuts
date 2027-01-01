import YangEvenCuts.InversePairStationarity
import YangEvenCuts.MajoranaBlockAction
import YangEvenCuts.MajoranaMixedExpansion
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseBlock_add_left (x y z:Reused.Fk (Fin d)):
    blockTensor (x+y) z=blockTensor x z+blockTensor y z:=by
  ext S
  rw [←blockUnion_split S]
  simp only [PiLp.add_apply,blockTensor_apply,add_mul]

theorem inverseBlock_add_right (x y z:Reused.Fk (Fin d)):
    blockTensor x (y+z)=blockTensor x y+blockTensor x z:=by
  ext S
  rw [←blockUnion_split S]
  simp only [PiLp.add_apply,blockTensor_apply,mul_add]

theorem inverseBlock_sub_left (x y z:Reused.Fk (Fin d)):
    blockTensor (x-y) z=blockTensor x z-blockTensor y z:=by
  ext S
  rw [←blockUnion_split S]
  simp only [PiLp.sub_apply,blockTensor_apply,sub_mul]

theorem inverseBlock_sub_right (x y z:Reused.Fk (Fin d)):
    blockTensor x (y-z)=blockTensor x y-blockTensor x z:=by
  ext S
  rw [←blockUnion_split S]
  simp only [PiLp.sub_apply,blockTensor_apply,mul_sub]

theorem inversePair_left (i j:Fin d) (x y:Reused.Fk (Fin d)):
    inversePairCreator (Fin.castAdd d i) (Fin.castAdd d j) (blockTensor x y)=
      blockTensor (inversePairCreator i j x) y:=by
  simp only [inversePairCreator,mul_apply_eq_comp,blockTensor_cre_left]

theorem inversePair_left_star (i j:Fin d) (x y:Reused.Fk (Fin d)):
    star (inversePairCreator (Fin.castAdd d i) (Fin.castAdd d j)) (blockTensor x y)=
      blockTensor (star (inversePairCreator i j) x) y:=by
  simp only [inversePairCreator,star_mul,←Reused.star_ann,star_star,mul_apply_eq_comp,blockTensor_ann_left]

theorem inversePair_right (i j:Fin d) (x y:Reused.Fk (Fin d)):
    inversePairCreator (Fin.natAdd d i) (Fin.natAdd d j) (blockTensor x y)=
      blockTensor x (inversePairCreator i j y):=by
  simp only [inversePairCreator,mul_apply_eq_comp,blockTensor_cre_right]
  rw [←mul_apply_eq_comp,fockParity_sq,one_apply_eq_self]

theorem inversePair_right_star (i j:Fin d) (x y:Reused.Fk (Fin d)):
    star (inversePairCreator (Fin.natAdd d i) (Fin.natAdd d j)) (blockTensor x y)=
      blockTensor x (star (inversePairCreator i j) y):=by
  simp only [inversePairCreator,star_mul,←Reused.star_ann,star_star,mul_apply_eq_comp,blockTensor_ann_right]
  rw [←mul_apply_eq_comp,fockParity_sq,one_apply_eq_self]

theorem inversePairRotation_left (i j:Fin d) (ζ:ℂ) (θ:ℝ) (x y:Reused.Fk (Fin d)):
    inversePairRotation (Fin.castAdd d i) (Fin.castAdd d j) ζ θ (blockTensor x y)=
      blockTensor (inversePairRotation i j ζ θ x) y:=by
  simp only [inversePairRotation,generalRotation,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,mul_apply_eq_comp,star_smul,one_apply_eq_self,
    inversePair_left,inversePair_left_star,map_smul,←blockTensor_smul_left',←inverseBlock_add_left,←inverseBlock_sub_left]
  simp only [smul_smul]
  rw [mul_comm ζ (star ζ)]

theorem inversePairRotation_right (i j:Fin d) (ζ:ℂ) (θ:ℝ) (x y:Reused.Fk (Fin d)):
    inversePairRotation (Fin.natAdd d i) (Fin.natAdd d j) ζ θ (blockTensor x y)=
      blockTensor x (inversePairRotation i j ζ θ y):=by
  simp only [inversePairRotation,generalRotation,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,mul_apply_eq_comp,star_smul,one_apply_eq_self,
    inversePair_right,inversePair_right_star,map_smul,←blockTensor_smul_right',←inverseBlock_add_right,←inverseBlock_sub_right]
  simp only [smul_smul]
  rw [mul_comm ζ (star ζ)]

end YangEvenCuts
