import YangEvenCuts.MajoranaMomentOverlap
import YangEvenCuts.RotationAngles

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

def doubledLabelLeft (i:Fin (d+d)) : Fin ((d+d)+(d+d)) :=
  Fin.addCases (fun j:Fin d=>Fin.castAdd (d+d) (Fin.castAdd d j))
    (fun j:Fin d=>Fin.natAdd (d+d) (Fin.castAdd d j)) i

def doubledLabelRight (i:Fin (d+d)) : Fin ((d+d)+(d+d)) :=
  Fin.addCases (fun j:Fin d=>Fin.castAdd (d+d) (Fin.natAdd d j))
    (fun j:Fin d=>Fin.natAdd (d+d) (Fin.natAdd d j)) i

theorem doubledLabelLeft_injective : Function.Injective (doubledLabelLeft (d:=d)) := by
  intro i j
  revert j
  refine Fin.addCases ?_ ?_ i <;> intro x j <;> refine Fin.addCases ?_ ?_ j <;>
    intro y h <;> have hv:=congrArg Fin.val h <;>
    simp only [doubledLabelLeft,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd] at hv <;>
    apply Fin.ext <;> simp only [Fin.val_castAdd,Fin.val_natAdd] <;> omega

theorem doubledLabelRight_injective : Function.Injective (doubledLabelRight (d:=d)) := by
  intro i j
  revert j
  refine Fin.addCases ?_ ?_ i <;> intro x j <;> refine Fin.addCases ?_ ?_ j <;>
    intro y h <;> have hv:=congrArg Fin.val h <;>
    simp only [doubledLabelRight,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd] at hv <;>
    apply Fin.ext <;> simp only [Fin.val_castAdd,Fin.val_natAdd] <;> omega

theorem doubledLabel_ne (i j:Fin (d+d)) : doubledLabelLeft i ≠ doubledLabelRight j := by
  refine Fin.addCases ?_ ?_ i <;> intro x <;> refine Fin.addCases ?_ ?_ j <;>
    intro y h <;> have hv:=congrArg Fin.val h <;>
    simp only [doubledLabelLeft,doubledLabelRight,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd] at hv <;> omega

noncomputable def majoranaD (i:Fin (d+d)) : MajoranaOp (d+d) :=
  majorana (d+d) (doubledLabelLeft i)*majorana (d+d) (doubledLabelRight i)

theorem majoranaD_star (i:Fin (d+d)) : star (majoranaD i)= -majoranaD i := by
  unfold majoranaD
  rw [star_mul,majorana_star,majorana_star,majorana_anti _ _ (doubledLabel_ne i i).symm]

theorem majoranaD_sq (i:Fin (d+d)) : majoranaD i*majoranaD i= -1 := by
  unfold majoranaD
  calc
    _ = majorana (d+d) (doubledLabelLeft i)*
      (majorana (d+d) (doubledLabelRight i)*majorana (d+d) (doubledLabelLeft i))*
      majorana (d+d) (doubledLabelRight i) := by noncomm_ring
    _ = _ := by rw [majorana_anti _ _ (doubledLabel_ne i i).symm]; simp [← mul_assoc,majorana_sq]

theorem majoranaD_commute (i j:Fin (d+d)) : Commute (majoranaD i) (majoranaD j) := by
  by_cases h:i=j
  · subst j; exact Commute.refl _
  let A:=majorana (d+d) (doubledLabelLeft i)
  let B:=majorana (d+d) (doubledLabelRight i)
  let C:=majorana (d+d) (doubledLabelLeft j)
  let D:=majorana (d+d) (doubledLabelRight j)
  have hBC:B*C= -(C*B):=majorana_anti _ _ (doubledLabel_ne j i).symm
  have hAC:A*C= -(C*A):=majorana_anti _ _ (fun e=>h (doubledLabelLeft_injective e))
  have hBD:B*D= -(D*B):=majorana_anti _ _ (fun e=>h (doubledLabelRight_injective e))
  have hAD:A*D= -(D*A):=majorana_anti _ _ (doubledLabel_ne i j)
  change A*B*(C*D)=C*D*(A*B)
  calc
    _ = A*(B*C)*D := by noncomm_ring
    _ = -(A*C)*(B*D) := by rw [hBC]; noncomm_ring
    _ = C*A*(B*D) := by rw [hAC]; noncomm_ring
    _ = -(C*(A*D)*B) := by rw [hBD]; noncomm_ring
    _ = _ := by rw [hAD]; noncomm_ring

theorem majoranaD_plus (i:Fin d) : majoranaD (Fin.castAdd d i)=
    majoranaPlus Reused.ann (Fin.castAdd d i)*majoranaPlus Reused.ann (Fin.natAdd d i) := by
  simp only [majoranaD,doubledLabelLeft,doubledLabelRight,Fin.addCases_left,majorana_left]

theorem majoranaD_minus (i:Fin d) : majoranaD (Fin.natAdd d i)=
    majoranaMinus Reused.ann (Fin.castAdd d i)*majoranaMinus Reused.ann (Fin.natAdd d i) := by
  simp only [majoranaD,doubledLabelLeft,doubledLabelRight,Fin.addCases_right,majorana_right]

theorem majoranaD_sum (i:Fin d) : majoranaD (Fin.castAdd d i)+majoranaD (Fin.natAdd d i)=
    (2:ℂ) • (physicalTransfer i-star (physicalTransfer i)) := by
  rw [majoranaD_plus,majoranaD_minus,majoranaPlus,majoranaPlus,majoranaMinus,majoranaMinus,
    smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul,physicalTransfer_star,physicalTransfer]
  let a:=Reused.ann (Fin.castAdd d i)
  let b:=Reused.ann (Fin.natAdd d i)
  have h:a*star b= -(star b*a):=car_mixed_neg Reused.ann Reused.car_ann _ _ (castAdd_ne_natAdd i i)
  rw [← Reused.star_ann,← Reused.star_ann]
  change (star a+a)*(star b+b)-(star a-a)*(star b-b)=_ 
  rw [show (star a+a)*(star b+b)-(star a-a)*(star b-b)=star a*b+a*star b+(star a*b+a*star b) by noncomm_ring,h,two_smul]
  change star a*b+ -(star b*a)+(star a*b+ -(star b*a))= -(star b*a)- -(star a*b)+(-(star b*a)- -(star a*b))
  abel

theorem physicalTransfer_sq (i:Fin d) : physicalTransfer i*physicalTransfer i=0 := by
  rw [← physicalTransfer_conj,← gauge_conj_mul,copyTransfer_sq,map_zero]

theorem physicalTransfer_star_sq (i:Fin d) : star (physicalTransfer i)*star (physicalTransfer i)=0 := by
  simpa only [star_mul,star_zero] using congrArg star (physicalTransfer_sq i)

theorem majoranaD_product (i:Fin d) : majoranaD (Fin.castAdd d i)*majoranaD (Fin.natAdd d i)=
    1-(2:ℂ) • (physicalTransfer i*star (physicalTransfer i)+star (physicalTransfer i)*physicalTransfer i) := by
  let A:=majoranaD (Fin.castAdd d i)
  let B:=majoranaD (Fin.natAdd d i)
  let C:=physicalTransfer i
  have h: A+B=(2:ℂ) • (C-star C):=majoranaD_sum i
  have h' := congrArg (fun X:MajoranaOp (d+d)=>X*X) h
  change (A+B)*(A+B)=_ at h'
  rw [show (A+B)*(A+B)=A*A+B*B+A*B+B*A by noncomm_ring,
    show A*A= -1 from majoranaD_sq _,show B*B= -1 from majoranaD_sq _,
    show B*A=A*B from (majoranaD_commute _ _).symm.eq,
    smul_mul_assoc,mul_smul_comm,smul_smul,
    show (C-star C)*(C-star C)=C*C+star C*star C-(C*star C+star C*C) by noncomm_ring,
    show C*C=0 from physicalTransfer_sq i,show star C*star C=0 from physicalTransfer_star_sq i] at h'
  change A*B=_
  apply sub_eq_zero.mp
  have hh : (2:ℂ) • (A*B-(1-(2:ℂ) • (C*star C+star C*C)))=0 := by
    calc
      _ = (-1 + -1 + A*B+A*B) - ((2:ℂ)*2) • (0+0-(C*star C+star C*C)) := by module
      _ = 0 := sub_eq_zero.mpr h'
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
/-- One physical plane rotation is exactly the product of its two Majorana rotations. -/
theorem majoranaD_local_rotation (i:Fin d) (θ:ℝ) :
    ( (Real.cos (θ/2):ℂ) • (1:MajoranaOp (d+d))+(Real.sin (θ/2):ℂ) • majoranaD (Fin.castAdd d i)) *
    ( (Real.cos (θ/2):ℂ) • (1:MajoranaOp (d+d))+(Real.sin (θ/2):ℂ) • majoranaD (Fin.natAdd d i)) =
    generalRotation (physicalTransfer i) (Real.cos θ) (Real.sin θ) := by
  let A:=majoranaD (Fin.castAdd d i)
  let B:=majoranaD (Fin.natAdd d i)
  let C:=physicalTransfer i
  let x:ℂ:=Real.cos (θ/2)
  let y:ℂ:=Real.sin (θ/2)
  have h₁:x*x+y*y=1:=by
    dsimp only [x,y]
    exact_mod_cast (show Real.cos (θ/2)*Real.cos (θ/2)+Real.sin (θ/2)*Real.sin (θ/2)=1 by
      nlinarith [Real.sin_sq_add_cos_sq (θ/2)])
  have h₂:-(2:ℂ)*(y*y)=((Real.cos θ-1:ℝ):ℂ):=by
    dsimp only [y]
    have h:=Real.cos_two_mul (θ/2)
    rw [show 2*(θ/2)=θ by ring] at h
    exact_mod_cast (show -(2:ℝ)*(Real.sin (θ/2)*Real.sin (θ/2))=Real.cos θ-1 by
      nlinarith [Real.sin_sq_add_cos_sq (θ/2)])
  have h₃:(2:ℂ)*(x*y)=(Real.sin θ:ℂ):=by
    dsimp only [x,y]
    have h:=Real.sin_two_mul (θ/2)
    rw [show 2*(θ/2)=θ by ring] at h
    exact_mod_cast (show (2:ℝ)*(Real.cos (θ/2)*Real.sin (θ/2))=Real.sin θ by nlinarith)
  change (x • 1+y • A)*(x • 1+y • B)=_
  calc
    _ = (x*x) • 1+(x*y) • (A+B)+(y*y) • (A*B) := by
      simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      module
    _ = _ := by
      rw [show A+B=(2:ℂ) • (C-star C) from majoranaD_sum i,
        show A*B=1-(2:ℂ) • (C*star C+star C*C) from majoranaD_product i]
      unfold generalRotation
      change _ = 1+((Real.cos θ-1:ℝ):ℂ) • (C*star C+star C*C)+(Real.sin θ:ℂ) • (C-star C)
      rw [← h₂,← h₃]
      calc
        _ = (x*x+y*y) • (1:MajoranaOp (d+d)) + (-(2:ℂ)*(y*y)) • (C*star C+star C*C) + ((2:ℂ)*(x*y)) • (C-star C) := by module
        _ = _ := by rw [h₁,one_smul]

end
end YangEvenCuts
