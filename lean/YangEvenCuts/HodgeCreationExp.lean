import YangEvenCuts.HodgePairCreation

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem evenCopy_add (x y:CopyFock (Fin d)) (hx:EvenCopy x) (hy:EvenCopy y) :
    EvenCopy (x+y) := by intro S T h; simp [hx S T h,hy S T h]

theorem evenCopy_real_smul (a:ℝ) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    EvenCopy ((a:ℂ) • x) := by intro S T h; simp [hx S T h]

set_option backward.isDefEq.respectTransparency false in
theorem doubleHodge_localCre (w:Fin d→ℝ) (i:Fin d) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    doubleHodge ((1+(w i:ℂ) • copyCre i) x)=(1+(w i:ℂ) • copyAnn i) (doubleHodge x) := by
  simp only [LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply,doubleHodge_add,
    doubleHodge_real_smul,doubleHodge_copyCre i x hx]

theorem evenCopy_localCre (w:Fin d→ℝ) (i:Fin d) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    EvenCopy ((1+(w i:ℂ) • copyCre i) x) := by
  simp only [LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply]
  exact evenCopy_add x _ hx (evenCopy_real_smul _ _ (evenCopy_copyCre i x hx))

noncomputable def creFactors (w:Fin d→ℝ) (s:Finset (Fin d)) : CopyOp (Fin d) :=
  s.noncommProd (fun i=>1+(w i:ℂ) • copyCre i) (by
    intro i hi j hj hij
    exact (Commute.one_right (1+(w i:ℂ) • copyCre i)).add_right
      ((Commute.one_left ((w j:ℂ) • copyCre j)).add_left (copyCre_scaled_comm w i j)))

noncomputable def annFactors (w:Fin d→ℝ) (s:Finset (Fin d)) : CopyOp (Fin d) :=
  s.noncommProd (fun i=>1+(w i:ℂ) • copyAnn i) (by
    intro i hi j hj hij
    exact (Commute.one_right (1+(w i:ℂ) • copyAnn i)).add_right
      ((Commute.one_left ((w j:ℂ) • copyAnn j)).add_left (copyAnn_scaled_comm w i j)))

set_option backward.isDefEq.respectTransparency false in
theorem creFactors_even_hodge (w:Fin d→ℝ) (s:Finset (Fin d)) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    EvenCopy (creFactors w s x) ∧ doubleHodge (creFactors w s x)=annFactors w s (doubleHodge x) := by
  induction s using Finset.induction_on with
  | empty => simpa [creFactors,annFactors,Finset.noncommProd_empty,one_apply_eq_self] using And.intro hx (rfl : doubleHodge x=doubleHodge x)
  | insert i s hnot ih =>
    rw [creFactors,annFactors,Finset.noncommProd_insert_of_notMem _ _ _ _ hnot,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hnot,mul_apply_eq_comp,mul_apply_eq_comp]
    change EvenCopy ((1+(w i:ℂ) • copyCre i) (creFactors w s x)) ∧
      doubleHodge ((1+(w i:ℂ) • copyCre i) (creFactors w s x))=(1+(w i:ℂ) • copyAnn i) (annFactors w s (doubleHodge x))
    exact ⟨evenCopy_localCre w i _ ih.1,by rw [doubleHodge_localCre w i _ ih.1,ih.2]⟩

theorem doubleHodge_copyCreation_exp (w:Fin d→ℝ) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    doubleHodge (IsNilpotent.exp (copyCreation w) x)=IsNilpotent.exp (copyContraction w) (doubleHodge x) := by
  rw [copyCreation_exp,copyContraction_exp]
  exact (creFactors_even_hodge w Finset.univ x hx).2

end
end YangEvenCuts
