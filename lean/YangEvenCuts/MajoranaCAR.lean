import YangEvenCuts.GenericPairCAR
import YangEvenCuts.TwoCopyTensor

namespace YangEvenCuts
open scoped BigOperators
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable (a:ι→EndOp E) (h:Reused.CAR a)

noncomputable def majoranaPlus (i:ι) : EndOp E := star (a i)+a i
noncomputable def majoranaMinus (i:ι) : EndOp E := Complex.I • (star (a i)-a i)

theorem majoranaPlus_star (i:ι) : star (majoranaPlus a i)=majoranaPlus a i := by
  simp [majoranaPlus,star_add,add_comm]

theorem majoranaMinus_star (i:ι) : star (majoranaMinus a i)=majoranaMinus a i := by
  simp [majoranaMinus,star_smul,Complex.star_def,Complex.conj_I,star_sub,neg_smul,smul_sub,sub_eq_add_neg,add_comm]

include h in
theorem majoranaPlus_sq (i:ι) : majoranaPlus a i*majoranaPlus a i=1 := by
  have h₁:=car_sq_zero a h i
  have h₂:star (a i)*star (a i)=0:=by simpa [star_mul] using congrArg star h₁
  have hh:a i*star (a i)+star (a i)*a i=1:=by simpa using h.car i i
  unfold majoranaPlus
  rw [show (star (a i)+a i)*(star (a i)+a i)=star (a i)*star (a i)+a i*a i+(a i*star (a i)+star (a i)*a i) by noncomm_ring]
  rw [h₁,h₂,hh]; simp

include h in
theorem majoranaMinus_sq (i:ι) : majoranaMinus a i*majoranaMinus a i=1 := by
  have h₁:=car_sq_zero a h i
  have h₂:star (a i)*star (a i)=0:=by simpa [star_mul] using congrArg star h₁
  have hh:a i*star (a i)+star (a i)*a i=1:=by simpa using h.car i i
  unfold majoranaMinus
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
  rw [show (star (a i)-a i)*(star (a i)-a i)=star (a i)*star (a i)+a i*a i-(a i*star (a i)+star (a i)*a i) by noncomm_ring]
  rw [h₁,h₂,hh]; simp

include h in
theorem majoranaPlusMinus_same (i:ι) : majoranaPlus a i*majoranaMinus a i= -(majoranaMinus a i*majoranaPlus a i) := by
  have ha:=car_sq_zero a h i
  have hb:star (a i)*star (a i)=0:=by simpa [star_mul] using congrArg star ha
  unfold majoranaPlus majoranaMinus
  rw [mul_smul_comm,smul_mul_assoc,← smul_neg]
  congr 1
  calc
    _ = star (a i)*star (a i)-a i*a i+a i*star (a i)-star (a i)*a i:=by noncomm_ring
    _ = -( (star (a i)-a i)*(star (a i)+a i)):=by
      rw [ha,hb]
      rw [show (star (a i)-a i)*(star (a i)+a i)=star (a i)*star (a i)-a i*a i+star (a i)*a i-a i*star (a i) by noncomm_ring,ha,hb]
      abel

include h in
theorem majorana_distinct_car (i j:ι) (hne:i≠j) :
    a i*a j= -(a j*a i) ∧ a i*star (a j)= -(star (a j)*a i) ∧
      star (a i)*a j= -(a j*star (a i)) ∧ star (a i)*star (a j)= -(star (a j)*star (a i)) := by
  refine ⟨car_anti_neg a h i j,car_mixed_neg a h i j hne,?_,?_⟩
  · rw [car_mixed_neg a h j i hne.symm,neg_neg]
  · simpa [star_mul,star_neg] using congrArg star (car_anti_neg a h j i)

include h in
theorem majoranaPlusPlus_distinct (i j:ι) (hne:i≠j) :
    majoranaPlus a i*majoranaPlus a j= -(majoranaPlus a j*majoranaPlus a i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=majorana_distinct_car a h i j hne
  unfold majoranaPlus
  simp only [add_mul,mul_add,h₁,h₂,h₃,h₄]
  abel

include h in
theorem majoranaPlusMinus_distinct (i j:ι) (hne:i≠j) :
    majoranaPlus a i*majoranaMinus a j= -(majoranaMinus a j*majoranaPlus a i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=majorana_distinct_car a h i j hne
  unfold majoranaPlus majoranaMinus
  rw [mul_smul_comm,smul_mul_assoc,← smul_neg]
  congr 1
  simp only [add_mul,mul_add,sub_mul,mul_sub,h₁,h₂,h₃,h₄]
  abel

include h in
theorem majoranaMinusMinus_distinct (i j:ι) (hne:i≠j) :
    majoranaMinus a i*majoranaMinus a j= -(majoranaMinus a j*majoranaMinus a i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=majorana_distinct_car a h i j hne
  unfold majoranaMinus
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← smul_neg]
  congr 1
  simp only [sub_mul,mul_sub,h₁,h₂,h₃,h₄]
  abel

include h in
theorem majoranaPlusMinus_all (i j:ι) :
    majoranaPlus a i*majoranaMinus a j= -(majoranaMinus a j*majoranaPlus a i) := by
  by_cases he:i=j
  · subst j; exact majoranaPlusMinus_same a h i
  · exact majoranaPlusMinus_distinct a h i j he

include h in
theorem majoranaMinusPlus_all (i j:ι) :
    majoranaMinus a i*majoranaPlus a j= -(majoranaPlus a j*majoranaMinus a i) := by
  rw [majoranaPlusMinus_all a h j i,neg_neg]

end
section
variable {d:ℕ}
abbrev MajoranaOp (d:ℕ) := EndOp (Reused.Fk (Fin d))

noncomputable def majorana (d:ℕ) (i:Fin (d+d)) : MajoranaOp d :=
  Fin.addCases (majoranaPlus Reused.ann) (majoranaMinus Reused.ann) i

theorem majorana_left (i:Fin d) : majorana d (Fin.castAdd d i)=majoranaPlus Reused.ann i := by
  unfold majorana
  exact Fin.addCases_left i

theorem majorana_right (i:Fin d) : majorana d (Fin.natAdd d i)=majoranaMinus Reused.ann i := by
  unfold majorana
  exact Fin.addCases_right i

theorem majorana_star (i:Fin (d+d)) : star (majorana d i)=majorana d i := by
  refine Fin.addCases ?_ ?_ i
  · intro j; simpa only [majorana_left,majorana_right] using majoranaPlus_star (a:=Reused.ann) j
  · intro j; simpa only [majorana_left,majorana_right] using majoranaMinus_star (a:=Reused.ann) j

theorem majorana_sq (i:Fin (d+d)) : majorana d i*majorana d i=1 := by
  refine Fin.addCases ?_ ?_ i
  · intro j; simpa only [majorana_left,majorana_right] using majoranaPlus_sq Reused.ann Reused.car_ann j
  · intro j; simpa only [majorana_left,majorana_right] using majoranaMinus_sq Reused.ann Reused.car_ann j

theorem majorana_anti (i j:Fin (d+d)) (hne:i≠j) : majorana d i*majorana d j= -(majorana d j*majorana d i) := by
  revert hne
  refine Fin.addCases ?_ ?_ i
  · intro x
    refine Fin.addCases ?_ ?_ j
    · intro y hne
      have hxy:x≠y:=fun h=>hne (congrArg (Fin.castAdd d) h)
      rw [majorana_left,majorana_left]
      exact majoranaPlusPlus_distinct (Reused.ann (ι:=Fin d)) Reused.car_ann x y hxy
    · intro y _
      rw [majorana_left,majorana_right]
      exact majoranaPlusMinus_all (Reused.ann (ι:=Fin d)) Reused.car_ann x y
  · intro x
    refine Fin.addCases ?_ ?_ j
    · intro y _
      rw [majorana_right,majorana_left]
      exact majoranaMinusPlus_all (Reused.ann (ι:=Fin d)) Reused.car_ann x y
    · intro y hne
      have hxy:x≠y:=fun h=>hne (congrArg (Fin.natAdd d) h)
      rw [majorana_right,majorana_right]
      exact majoranaMinusMinus_distinct (Reused.ann (ι:=Fin d)) Reused.car_ann x y hxy

end
end YangEvenCuts
