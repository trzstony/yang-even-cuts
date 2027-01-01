import YangEvenCuts.PrimitiveMatrixCAR
import YangEvenCuts.WickContractionCost

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}
abbrev WickLabel (d:ℕ) := Fin (d+d)
abbrev WickOp (d:ℕ) := EndOp (Reused.Fk (Fin d))

noncomputable def wickLetter (d:ℕ) (a:WickLabel d) : WickOp d :=
  Fin.addCases Reused.cre Reused.ann a

theorem wickLetter_left (i:Fin d) : wickLetter d (Fin.castAdd d i)=Reused.cre i := Fin.addCases_left i
theorem wickLetter_right (i:Fin d) : wickLetter d (Fin.natAdd d i)=Reused.ann i := Fin.addCases_right i

def wickPartner (d:ℕ) (a:WickLabel d) : WickLabel d :=
  Fin.addCases (Fin.natAdd d) (Fin.castAdd d) a

theorem wickPartner_left (i:Fin d) : wickPartner d (Fin.castAdd d i)=Fin.natAdd d i:=Fin.addCases_left i
theorem wickPartner_right (i:Fin d) : wickPartner d (Fin.natAdd d i)=Fin.castAdd d i:=Fin.addCases_right i

theorem wickPartner_involutive (a:WickLabel d) : wickPartner d (wickPartner d a)=a := by
  refine Fin.addCases ?_ ?_ a <;> intro j
  · rw [wickPartner_left,wickPartner_right]
  · rw [wickPartner_right,wickPartner_left]

theorem wickLetter_star (a:WickLabel d) : star (wickLetter d a)=wickLetter d (wickPartner d a) := by
  refine Fin.addCases ?_ ?_ a <;> intro j
  · rw [wickLetter_left,wickPartner_left,wickLetter_right,← Reused.star_ann,star_star]
  · rw [wickLetter_right,wickPartner_right,wickLetter_left,Reused.star_ann]

noncomputable def wickD (b:ℝ) (a c:WickLabel d) : ℂ :=
  Fin.addCases (fun i:Fin d=>Fin.addCases (fun _ :Fin d=>0) (fun j=>if i=j then (b:ℂ) else 0) c)
    (fun i:Fin d=>Fin.addCases (fun j=>if i=j then (1-b:ℂ) else 0) (fun _ :Fin d=>0) c) a

theorem wickD_LL (b:ℝ) (i j:Fin d) : wickD b (Fin.castAdd d i) (Fin.castAdd d j)=0 := by
  unfold wickD; rw [Fin.addCases_left,Fin.addCases_left]
theorem wickD_RR (b:ℝ) (i j:Fin d) : wickD b (Fin.natAdd d i) (Fin.natAdd d j)=0 := by
  unfold wickD; rw [Fin.addCases_right,Fin.addCases_right]
theorem wickD_LR (b:ℝ) (i j:Fin d) :
    wickD b (Fin.castAdd d i) (Fin.natAdd d j)=if i=j then (b:ℂ) else 0 := by
  unfold wickD; rw [Fin.addCases_left,Fin.addCases_right]
theorem wickD_RL (b:ℝ) (i j:Fin d) :
    wickD b (Fin.natAdd d i) (Fin.castAdd d j)=if i=j then (1-b:ℂ) else 0 := by
  unfold wickD; rw [Fin.addCases_right,Fin.addCases_left]

theorem wickD_partner_support (b:ℝ) (a c:WickLabel d) (h:c≠wickPartner d a) : wickD b a c=0 := by
  revert h
  refine Fin.addCases ?_ ?_ a <;> intro i <;> refine Fin.addCases ?_ ?_ c <;> intro j h
  · exact wickD_LL b i j
  · rw [wickPartner_left] at h
    rw [wickD_LR,if_neg (fun he=>h (congrArg (Fin.natAdd d) he.symm))]
  · rw [wickPartner_right] at h
    rw [wickD_RL,if_neg (fun he=>h (congrArg (Fin.castAdd d) he.symm))]
  · exact wickD_RR b i j

theorem wickD_star_partner (b:ℝ) (a c:WickLabel d) :
    star (wickD b a c)=wickD b (wickPartner d c) (wickPartner d a) := by
  refine Fin.addCases ?_ ?_ a <;> intro i <;> refine Fin.addCases ?_ ?_ c <;> intro j
  · rw [wickD_LL,wickPartner_left,wickPartner_left,wickD_RR,star_zero]
  · rw [wickD_LR,wickPartner_right,wickPartner_left,wickD_LR]
    by_cases h:i=j <;> simp [h,eq_comm]
  · rw [wickD_RL,wickPartner_left,wickPartner_right,wickD_RL]
    by_cases h:i=j <;> simp [h,eq_comm,star_sub]
  · rw [wickD_RR,wickPartner_right,wickPartner_right,wickD_LL,star_zero]

theorem wickLetter_car (b:ℝ) (a c:WickLabel d) :
    wickLetter d a*wickLetter d c+wickLetter d c*wickLetter d a=(wickD b a c+wickD b c a) • 1 := by
  refine Fin.addCases ?_ ?_ a <;> intro i <;> refine Fin.addCases ?_ ?_ c <;> intro j
  · rw [wickLetter_left,wickLetter_left,wickD_LL,wickD_LL,add_zero,zero_smul]
    have hh:=congrArg star ((Reused.car_ann (ι:=Fin d)).anti j i)
    simpa only [star_add,star_mul,Reused.star_ann,star_zero] using hh
  · rw [wickLetter_left,wickLetter_right,wickD_LR,wickD_RL]
    have hh:Reused.ann j*Reused.cre i+Reused.cre i*Reused.ann j=if j=i then 1 else 0:=by
      simpa only [Reused.star_ann] using (Reused.car_ann (ι:=Fin d)).car j i
    rw [add_comm,hh]
    by_cases h:i=j
    · subst j; simp
    · have hj:j≠i:=fun e=>h e.symm
      simp [h,hj]
  · rw [wickLetter_right,wickLetter_left,wickD_RL,wickD_LR]
    have hh:Reused.ann i*Reused.cre j+Reused.cre j*Reused.ann i=if i=j then 1 else 0:=by
      simpa only [Reused.star_ann] using (Reused.car_ann (ι:=Fin d)).car i j
    rw [hh]
    by_cases h:i=j
    · subst j; simp
    · have hj:j≠i:=fun e=>h e.symm
      simp [h,hj]
  · rw [wickLetter_right,wickLetter_right,wickD_RR,wickD_RR,add_zero,zero_smul]
    exact (Reused.car_ann (ι:=Fin d)).anti i j

end
end YangEvenCuts
