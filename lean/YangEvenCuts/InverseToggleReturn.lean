import YangEvenCuts.InverseOrbitParity
import YangEvenCuts.MajoranaMixing
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 450000
variable {d:ℕ}

theorem inverseD_commute_rotation (j:Fin (d+d)) (θ:ℝ) (S:Finset (Fin (d+d))):
    Commute (majoranaD j) (commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) S):=by
  induction S using Finset.induction_on with
  | empty=>
    have h:commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (∅:Finset (Fin (d+d)))=1:=Finset.noncommProd_empty _ _
    rw [h]; exact Commute.one_right _
  | insert i S hi ih=>
    rw [commutingProduct_insert _ _ _ _ hi]
    exact (((Commute.one_right _).smul_right _).add_right ((majoranaD_commute j i).smul_right _)).mul_right ih

theorem inverseD_inner (j:Fin (d+d)) (x y:Reused.Fk (Fin (d+d))):
    ⟪majoranaD j x,majoranaD j y⟫_ℂ=⟪x,y⟫_ℂ:=by
  rw [←LinearMap.adjoint_inner_right,←LinearMap.star_eq_adjoint,←mul_apply_eq_comp,majoranaD_star,neg_mul,majoranaD_sq,neg_neg,one_apply_eq_self]

theorem inverseToggle_mixed_return (j:Fin (d+d)) (x y:Reused.Fk (Fin d)) (p:ℕ) (hx:InverseFixedParity p x) (θ:ℝ):
    ⟪blockTensor (majorana d j x) (majorana d j y),
      majoranaRotation d θ (blockTensor (majorana d j x) (majorana d j y))⟫_ℂ =
    ⟪blockTensor x y,majoranaRotation d θ (blockTensor x y)⟫_ℂ:=by
  let D:=majoranaD j
  let R:=majoranaRotation d θ
  let v:=blockTensor x y
  let w:=blockTensor (majorana d j x) (majorana d j y)
  have hv:D v=(-1:ℂ)^p • w:=by
    rw [show D v=majoranaD j (blockTensor x y) from rfl,blockTensor_majoranaD,(inverseParityEigen x p).1 hx,map_smul,blockTensor_smul_left']
  have hc:Commute D R:=inverseD_commute_rotation j θ _
  have hh:⟪D v,R (D v)⟫_ℂ=⟪v,R v⟫_ℂ:=by
    rw [←mul_apply_eq_comp,hc.symm.eq,mul_apply_eq_comp]
    exact inverseD_inner j _ _
  rw [hv,map_smul,inner_smul_left,inner_smul_right] at hh
  have hs:star ((-1:ℂ)^p)*(-1:ℂ)^p=1:=by
    rw [star_pow,show star (-1:ℂ)=-1 by simp,←mul_pow]; simp
  have hh':star ((-1:ℂ)^p)*((-1:ℂ)^p*⟪w,R w⟫_ℂ)=⟪v,R v⟫_ℂ:=hh
  rw [←mul_assoc,hs,one_mul] at hh'
  exact hh'

theorem inverseToggle_return (i:Fin d) (x:Reused.Fk (Fin d)) (p:ℕ) (hx:InverseFixedParity p x) (θ:ℝ):
    majoranaRotationReturn (majoranaPlus Reused.ann i x) θ=majoranaRotationReturn x θ:=by
  have h:=congrArg Complex.re (inverseToggle_mixed_return (Fin.castAdd d i) x x p hx θ)
  rw [majorana_left] at h
  exact h
end YangEvenCuts
