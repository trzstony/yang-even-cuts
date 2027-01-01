import YangEvenCuts.InverseDegreeMean
import YangEvenCuts.MajoranaParity
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 400000
variable {d:ℕ}

def inverseToggleSet (i:Fin d) (S:Finset (Fin d)):Finset (Fin d):=if i∈S then S.erase i else insert i S

theorem inverseToggleSet_involutive (i:Fin d) (S:Finset (Fin d)):
    inverseToggleSet i (inverseToggleSet i S)=S:=by
  unfold inverseToggleSet
  by_cases h:i∈S
  · rw [if_pos h,if_neg (Finset.notMem_erase _ _),Finset.insert_erase h]
  · rw [if_neg h,if_pos (Finset.mem_insert_self _ _),Finset.erase_insert h]

def inverseToggleEquiv (i:Fin d):Finset (Fin d)≃Finset (Fin d) where
  toFun:=inverseToggleSet i
  invFun:=inverseToggleSet i
  left_inv:=inverseToggleSet_involutive i
  right_inv:=inverseToggleSet_involutive i

theorem inverseToggle_coeff_norm (i:Fin d) (f:Reused.Fk (Fin d)) (S:Finset (Fin d)):
    ‖majoranaPlus Reused.ann i f S‖=‖f (inverseToggleSet i S)‖:=by
  unfold majoranaPlus
  rw [LinearMap.add_apply,PiLp.add_apply,Reused.star_ann,Reused.cre_apply,Reused.ann_apply]
  unfold inverseToggleSet
  by_cases h:i∈S <;> simp [h,norm_mul,Reused.sg,norm_pow]

theorem inverseToggle_exp_weight (i:Fin d) (z:ℝ) (S:Finset (Fin d)):
    Real.exp (-z*((inverseToggleSet i S).card:ℝ))=
      (if i∈S then Real.exp z else Real.exp (-z))*Real.exp (-z*(S.card:ℝ)):=by
  unfold inverseToggleSet
  by_cases h:i∈S
  · rw [if_pos h,Finset.card_erase_of_mem h,Nat.cast_sub (Finset.card_pos.mpr ⟨i,h⟩)]
    rw [if_pos h,←Real.exp_add]
    congr 1
    push_cast
    ring
  · rw [if_neg h,Finset.card_insert_of_notMem h,if_neg h,←Real.exp_add]
    congr 1
    push_cast
    ring

theorem inverseToggle_objective (i:Fin d) (z:ℝ) (f:Reused.Fk (Fin d)):
    let T:=inverseDamp z f
    let P:=‖T‖^2
    let g:=‖Reused.ann i T‖^2
    ‖inverseDamp z (majoranaPlus Reused.ann i f)‖^2=
      Real.exp z*g+Real.exp (-z)*(P-g):=by
  dsimp only
  rw [inverseDamp_norm_sq]
  simp_rw [inverseToggle_coeff_norm]
  let E:=inverseToggleEquiv i
  have he:(∑ S:Finset (Fin d),Real.exp (-z*(S.card:ℝ))*‖f (inverseToggleSet i S)‖^2)=
      ∑ S:Finset (Fin d),Real.exp (-z*((inverseToggleSet i S).card:ℝ))*‖f S‖^2:=by
    apply Fintype.sum_equiv E
    intro S
    change _ = Real.exp (-z*((inverseToggleSet i (inverseToggleSet i S)).card:ℝ))*‖f (inverseToggleSet i S)‖^2
    rw [inverseToggleSet_involutive]
  rw [he]
  simp_rw [inverseToggle_exp_weight]
  rw [inverse_ann_mass]
  have hh (S:Finset (Fin d)):‖inverseDamp z f S‖^2=Real.exp (-z*(S.card:ℝ))*‖f S‖^2:=by
    rw [inverseDamp_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [mul_assoc,←hh]
  rw [EuclideanSpace.norm_sq_eq,←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases h:i∈S <;> simp [h] <;> ring

theorem inverseToggle_stationary (i:Fin d) (z:ℝ) (hz:0<z) (f:Reused.Fk (Fin d))
    (hmax:‖inverseDamp z (majoranaPlus Reused.ann i f)‖^2≤‖inverseDamp z f‖^2):
    ‖Reused.ann i (inverseDamp z f)‖^2≤‖inverseDamp z f‖^2/(1+Real.exp z) ∧
      ‖Reused.ann i (inverseDamp z f)‖^2≤‖inverseDamp z f‖^2/2:=by
  let P:=‖inverseDamp z f‖^2
  let g:=‖Reused.ann i (inverseDamp z f)‖^2
  rw [inverseToggle_objective] at hmax
  change Real.exp z*g+Real.exp (-z)*(P-g)≤P at hmax
  have h:=mul_le_mul_of_nonneg_left hmax (Real.exp_nonneg z)
  simp only [mul_add,←mul_assoc] at h
  rw [show Real.exp z*Real.exp (-z)=1 by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero],one_mul] at h
  have he:1<Real.exp z:=by rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr hz
  have hfact:(Real.exp z-1)*((1+Real.exp z)*g-P)≤0:=by nlinarith only [h]
  have hl:(1+Real.exp z)*g-P≤0:=nonpos_of_mul_nonpos_right hfact (by linarith)
  have hg:g≤P/(1+Real.exp z):=(le_div_iff₀ (by positivity)).2 (by linarith)
  refine ⟨hg,hg.trans ?_⟩
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
end YangEvenCuts
