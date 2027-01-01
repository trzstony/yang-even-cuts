import YangEvenCuts.InverseOddRotation
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {d:ℕ}

noncomputable def inversePhaseAnn (q:Fin d→ℂ) (i:Fin d):MajoranaOp d:=q i • Reused.ann i

theorem inversePhaseAnn_CAR (q:Fin d→ℂ) (hq:∀ i,‖q i‖=1):Reused.CAR (inversePhaseAnn q):=by
  constructor
  · intro i j
    unfold inversePhaseAnn
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (q j) (q i),←smul_add,(Reused.car_ann (ι:=Fin d)).anti,smul_zero]
  · intro i j
    unfold inversePhaseAnn
    simp only [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (star (q j)) (q i),←smul_add,(Reused.car_ann (ι:=Fin d)).car]
    by_cases h:i=j
    · subst j
      have hh:q i*star (q i)=1:=by rw [Complex.star_def,Complex.mul_conj',hq i]; norm_num
      simp only [if_pos rfl,starRingEnd_apply,hh,one_smul]
    · simp [h]

theorem inverseOdd_phasePlus (q:Fin d→ℂ) (i:Fin d):majoranaPlus (inversePhaseAnn q) i∈inverseOddSpan d:=by
  unfold majoranaPlus inversePhaseAnn
  rw [star_smul,Reused.star_ann]
  exact (inverseOddSpan d).add_mem ((inverseOddSpan d).smul_mem _ (inverseOdd_cre i)) ((inverseOddSpan d).smul_mem _ (inverseOdd_ann i))

theorem inverseOdd_phaseMinus (q:Fin d→ℂ) (i:Fin d):majoranaMinus (inversePhaseAnn q) i∈inverseOddSpan d:=by
  unfold majoranaMinus inversePhaseAnn
  rw [star_smul,Reused.star_ann]
  exact (inverseOddSpan d).smul_mem _ ((inverseOddSpan d).sub_mem ((inverseOddSpan d).smul_mem _ (inverseOdd_cre i)) ((inverseOddSpan d).smul_mem _ (inverseOdd_ann i)))

theorem inverse_half_factor (A B C:MajoranaOp d) (hAA:A*A= -1) (hBB:B*B= -1) (hAB:Commute A B)
    (hC:C*C=0) (hJ:C-star C=(1/2:ℂ) • (A+B)) (t:ℝ):
    ((Real.cos (t/2):ℂ) • 1+(Real.sin (t/2):ℂ) • A)*
      ((Real.cos (t/2):ℂ) • 1+(Real.sin (t/2):ℂ) • B)=generalRotation C (Real.cos t) (Real.sin t):=by
  let c:ℂ:=Real.cos (t/2)
  let s:ℂ:=Real.sin (t/2)
  have hs:c*c+s*s=1:=by dsimp [c,s]; exact_mod_cast (show Real.cos (t/2)*Real.cos (t/2)+Real.sin (t/2)*Real.sin (t/2)=1 by nlinarith [Real.sin_sq_add_cos_sq (t/2)])
  have hh:=majorana_half_angle t
  have hJ2:(C-star C)^2= -(1/2:ℂ) • (1:MajoranaOp d)+(1/2:ℂ) • (A*B):=by
    rw [hJ,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,mul_add,hAA,hBB,hAB.symm.eq]
    module
  rw [inverse_rotation_polynomial C hC,hJ2,hJ]
  change (c • 1+s • A)*(c • 1+s • B)=_
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one]
  rw [←hh.1,←hh.2]
  change _=1+(1-(c^2-s^2)) • (-(1/2:ℂ) • (1:MajoranaOp d)+(1/2:ℂ) • (A*B))+
    (2*c*s*(1/2)) • (A+B)
  rw [show c^2=1-s^2 by rw [←hs]; ring]
  simp only [smul_add,smul_smul]
  -- keep the scalar identity visible to the module tactic
  have he:c*c=1-s*s:=by rw [←hs]; ring
  rw [he]
  module

theorem inversePlane_phase_factor (i j:Fin d) (hij:i≠j) (ζ:ℂ) (hζ:‖ζ‖=1) (t:ℝ):
    let q:Fin d→ℂ:=fun k=>if k=i then star ζ else 1
    let P:=majoranaPlus (inversePhaseAnn q)
    let Q:=majoranaMinus (inversePhaseAnn q)
    inversePairRotation i j ζ t=inverseSimpleRotation (P i) (P j) (t/2)*inverseSimpleRotation (Q i) (-Q j) (t/2):=by
  let q:Fin d→ℂ:=fun k=>if k=i then star ζ else 1
  let a:=inversePhaseAnn q
  let P:=majoranaPlus a
  let Q:=majoranaMinus a
  have hq:∀ k,‖q k‖=1:=by intro k; by_cases h:k=i <;> simp [q,h,hζ]
  have hcar:=inversePhaseAnn_CAR q hq
  let X:=P i*P j
  let Y:=Q i*(-Q j)
  have hXX:X*X= -1:=by
    unfold X
    calc
      _=P i*(P j*P i)*P j:=by noncomm_ring
      _= -(P i*P i)*(P j*P j):=by rw [show P j*P i= -(P i*P j) from majoranaPlusPlus_distinct a hcar j i hij.symm]; noncomm_ring
      _=_:=by rw [show P i*P i=1 from majoranaPlus_sq a hcar i,show P j*P j=1 from majoranaPlus_sq a hcar j,neg_mul,one_mul]
  have hYY:Y*Y= -1:=by
    unfold Y
    calc
      _=Q i*(Q j*Q i)*Q j:=by noncomm_ring
      _= -(Q i*Q i)*(Q j*Q j):=by rw [show Q j*Q i= -(Q i*Q j) from majoranaMinusMinus_distinct a hcar j i hij.symm]; noncomm_ring
      _=_:=by rw [show Q i*Q i=1 from majoranaMinus_sq a hcar i,show Q j*Q j=1 from majoranaMinus_sq a hcar j,neg_mul,one_mul]
  have hXY:Commute X Y:=by
    unfold X Y
    rw [mul_neg]
    exact (show Commute (P i*P j) (Q i*Q j) from even_pair_commute _ _ _ _
      (majoranaPlusMinus_all a hcar i i) (majoranaPlusMinus_all a hcar i j) (majoranaPlusMinus_all a hcar j i) (majoranaPlusMinus_all a hcar j j)).neg_right
  have hJ:ζ • inversePairCreator i j-star (ζ • inversePairCreator i j)=(1/2:ℂ) • (X+Y):=by
    unfold X Y P Q majoranaPlus majoranaMinus a inversePhaseAnn q inversePairCreator
    simp only [if_pos rfl,if_true,if_neg hij.symm,one_smul,star_smul,star_star,star_mul,Reused.star_ann]
    rw [mul_neg,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
    simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul]
    have hanti:Reused.ann i*Reused.ann j= -(Reused.ann j*Reused.ann i):=car_anti_neg _ Reused.car_ann i j
    rw [hanti]
    simp only [smul_neg,smul_add,smul_sub]
    rw [show star (Reused.cre j)=Reused.ann j by rw [←Reused.star_ann,star_star],show star (Reused.cre i)=Reused.ann i by rw [←Reused.star_ann,star_star]]
    module
  change generalRotation (ζ • inversePairCreator i j) (Real.cos t) (Real.sin t)=_
  symm
  exact inverse_half_factor X Y _ hXX hYY hXY (inversePhaseCreator_sq i j ζ) hJ t

theorem inverseOdd_plane_conj (i j:Fin d) (hij:i≠j) (ζ:ℂ) (hζ:‖ζ‖=1) (t:ℝ) (A:MajoranaOp d) (hA:A∈inverseOddSpan d):
    inversePairRotation i j ζ t*A*star (inversePairRotation i j ζ t)∈inverseOddSpan d:=by
  let q:Fin d→ℂ:=fun k=>if k=i then star ζ else 1
  let a:=inversePhaseAnn q
  have hq:∀ k,‖q k‖=1:=by intro k; by_cases h:k=i <;> simp [q,h,hζ]
  have hcar:=inversePhaseAnn_CAR q hq
  rw [inversePlane_phase_factor i j hij ζ hζ t]
  change (inverseSimpleRotation (majoranaPlus a i) (majoranaPlus a j) (t/2)*inverseSimpleRotation (majoranaMinus a i) (-majoranaMinus a j) (t/2))*A*star _∈inverseOddSpan d
  apply inverseOddConj_mul _ _ _ _ _ hA
  · intro L hL
    exact inverseSimpleRotation_odd _ _ _ (inverseOdd_phasePlus q i) (inverseOdd_phasePlus q j) hL
      (majoranaPlus_star a i) (majoranaPlus_star a j) (majoranaPlus_sq a hcar i) (majoranaPlus_sq a hcar j) (majoranaPlusPlus_distinct a hcar i j hij) _
  · intro L hL
    apply inverseSimpleRotation_odd _ _ _ (inverseOdd_phaseMinus q i) ((inverseOddSpan d).neg_mem (inverseOdd_phaseMinus q j)) hL
    · exact majoranaMinus_star a i
    · rw [star_neg,majoranaMinus_star]
    · exact majoranaMinus_sq a hcar i
    · rw [neg_mul_neg,majoranaMinus_sq a hcar j]
    · rw [mul_neg,neg_mul,neg_neg,majoranaMinusMinus_distinct a hcar i j hij,neg_neg]

end YangEvenCuts
