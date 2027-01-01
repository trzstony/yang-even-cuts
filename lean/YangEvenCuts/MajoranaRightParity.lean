import YangEvenCuts.MajoranaHistoryWeights

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def secondBlockParity (d:ℕ) : MajoranaOp (d+d) :=
  fockD (blockWeights (fun _ :Fin d=>1) (fun _ :Fin d=>-1))

theorem secondBlockParity_star : star (secondBlockParity d)=secondBlockParity d:=fockD_star _

theorem secondBlockParity_sq : secondBlockParity d*secondBlockParity d=1 := by
  unfold secondBlockParity
  rw [fockD_mul]
  have h:(fun i:Fin (d+d)=>blockWeights (fun _ :Fin d=>1) (fun _ :Fin d=>-1) i*
    blockWeights (fun _ :Fin d=>1) (fun _ :Fin d=>-1) i)=(fun _=>1):=by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; rw [blockWeights_right]; norm_num
  rw [h,fockD_one]

theorem secondBlockParity_tensor (x y:Reused.Fk (Fin d)) (hy:IsEvenFock y) :
    secondBlockParity d (blockTensor x y)=blockTensor x y := by
  unfold secondBlockParity
  rw [blockTensor_weight,fockD_one,one_apply_eq_self,show fockD (fun _ :Fin d=>-1)=fockParity d from rfl,fockParity_even y hy]

theorem secondBlockParity_ann (i:Fin (d+d)) :
    secondBlockParity d*Reused.ann i=
      (blockWeights (fun _ :Fin d=>1) (fun _ :Fin d=>-1) i:ℂ) • (Reused.ann i*secondBlockParity d) := by
  let b:=blockWeights (fun _ :Fin d=>1) (fun _ :Fin d=>-1)
  have hb:(b i:ℂ)*(b i:ℂ)=1:=by
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [b]
    · intro j; dsimp only [b]; rw [blockWeights_right]; norm_num
  change fockD b*Reused.ann i=_
  rw [show Reused.ann i*secondBlockParity d=_ from fockD_ann b i,smul_smul,hb,one_smul]

theorem secondBlockParity_cre (i:Fin (d+d)) :
    secondBlockParity d*Reused.cre i=
      (blockWeights (fun _ :Fin d=>1) (fun _ :Fin d=>-1) i:ℂ) • (Reused.cre i*secondBlockParity d) := fockD_cre _ _

theorem secondBlockParity_majorana_left (j:Fin (d+d)) :
    Commute (secondBlockParity d) (majorana (d+d) (doubledLabelLeft j)) := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    change secondBlockParity d*majorana (d+d) (doubledLabelLeft (Fin.castAdd d i))=_
    simp only [doubledLabelLeft,Fin.addCases_left,majorana_left,majoranaPlus,Reused.star_ann,mul_add,add_mul,
      secondBlockParity_cre,secondBlockParity_ann,blockWeights_left,Complex.ofReal_one,one_smul]
  · intro i
    change secondBlockParity d*majorana (d+d) (doubledLabelLeft (Fin.natAdd d i))=_
    simp only [doubledLabelLeft,Fin.addCases_right,majorana_right,majoranaMinus,Reused.star_ann,mul_smul_comm,smul_mul_assoc,
      mul_sub,sub_mul,secondBlockParity_cre,secondBlockParity_ann,blockWeights_left,Complex.ofReal_one,one_smul]

theorem secondBlockParity_majorana_right (j:Fin (d+d)) :
    secondBlockParity d*majorana (d+d) (doubledLabelRight j)=-(majorana (d+d) (doubledLabelRight j)*secondBlockParity d) := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [doubledLabelRight,Fin.addCases_left,majorana_left,majoranaPlus,Reused.star_ann,mul_add,add_mul,
      secondBlockParity_cre,secondBlockParity_ann,blockWeights_right,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
    abel
  · intro i
    simp only [doubledLabelRight,Fin.addCases_right,majorana_right,majoranaMinus,Reused.star_ann,mul_smul_comm,smul_mul_assoc,
      mul_sub,sub_mul,secondBlockParity_cre,secondBlockParity_ann,blockWeights_right,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
    rw [← smul_neg]
    congr 1
    abel

theorem secondBlockParity_majoranaD (j:Fin (d+d)) :
    secondBlockParity d*majoranaD j=-(majoranaD j*secondBlockParity d) := by
  unfold majoranaD
  rw [← mul_assoc,(secondBlockParity_majorana_left j).eq,mul_assoc,secondBlockParity_majorana_right,mul_neg,← mul_assoc]

theorem secondBlockParity_factor (θ:ℝ) (j:Fin (d+d)) :
    secondBlockParity d*majoranaRotationFactor θ j=majoranaRotationFactor (-θ) j*secondBlockParity d := by
  unfold majoranaRotationFactor
  rw [show (-θ)/2= -(θ/2) by ring,Real.cos_neg,Real.sin_neg]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,secondBlockParity_majoranaD,
    Complex.ofReal_neg,neg_smul,smul_neg,neg_mul,smul_mul_assoc]

theorem secondBlockParity_product (θ:ℝ) (s:Finset (Fin (d+d))) :
    secondBlockParity d*commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s=
    commutingProduct (majoranaRotationFactor (-θ)) (majoranaRotationFactor_commute (-θ)) s*secondBlockParity d := by
  induction s using Finset.induction_on with
  | empty =>
    have h0:∀ t:ℝ,commutingProduct (majoranaRotationFactor t) (majoranaRotationFactor_commute t) (∅:Finset (Fin (d+d)))=1:=fun _=>Finset.noncommProd_empty _ _
    rw [h0,h0,mul_one,one_mul]
  | insert j s hj ih =>
    rw [commutingProduct_insert _ _ _ _ hj,commutingProduct_insert _ _ _ _ hj,← mul_assoc,secondBlockParity_factor,mul_assoc,ih,← mul_assoc]

theorem majoranaRotationProduct_factor_commute (θ:ℝ) (s:Finset (Fin (d+d))) (j:Fin (d+d)) :
    Commute (commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s)
        (majoranaRotationFactor θ j) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0:commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (∅:Finset (Fin (d+d)))=1:=Finset.noncommProd_empty _ _
    rw [h0]; exact Commute.one_left _
  | insert k s hk ih =>
    rw [commutingProduct_insert _ _ _ _ hk]
    exact (majoranaRotationFactor_commute θ k j).mul_left ih

theorem majoranaRotationProduct_star (θ:ℝ) (s:Finset (Fin (d+d))) :
    star (commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s)=
      commutingProduct (majoranaRotationFactor (-θ)) (majoranaRotationFactor_commute (-θ)) s := by
  induction s using Finset.induction_on with
  | empty =>
    have h0:∀ t:ℝ,commutingProduct (majoranaRotationFactor t) (majoranaRotationFactor_commute t) (∅:Finset (Fin (d+d)))=1:=fun _=>Finset.noncommProd_empty _ _
    rw [h0,h0,star_one]
  | insert j s hj ih =>
    rw [commutingProduct_insert _ _ _ _ hj,commutingProduct_insert _ _ _ _ hj,star_mul,ih,majoranaRotationFactor_star]
    exact (majoranaRotationProduct_factor_commute (-θ) s j).eq

theorem secondBlockParity_rotation (θ:ℝ) : secondBlockParity d*majoranaRotation d θ=star (majoranaRotation d θ)*secondBlockParity d := by
  unfold majoranaRotation
  rw [secondBlockParity_product,majoranaRotationProduct_star]

end
end YangEvenCuts
