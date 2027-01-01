import YangEvenCuts.MajoranaParityMixing

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem fockParity_monomial_apply_eigen (x:Reused.Fk (Fin d)) (n:ℕ) (hx:HasFockParity x n) (I:Finset (Fin (d+d))) :
    fockParity d (majoranaMonomial I x)=((-1:ℂ)^I.card*(-1:ℂ)^n) • majoranaMonomial I x := by
  have hh:=congrArg (fun A:MajoranaOp d=>A x) (fockParity_monomial I)
  unfold HasFockParity at hx
  simpa only [mul_apply_eq_comp,LinearMap.smul_apply,hx,map_smul,smul_smul] using hh

theorem mixedAction_right_step_eigen (a b:ℂ) (x y:Reused.Fk (Fin d)) (n:ℕ) (hx:HasFockParity x n) (i:Fin (d+d))
    (I J:Finset (Fin (d+d))) (hI:∀ j∈I,i<j) (hJ:∀ j∈J,i<j) :
    (b • majorana (d+d) (doubledLabelRight i)) (mixedActionTerm a (b*(-1:ℂ)^n) x y I J)=
      mixedActionTerm a (b*(-1:ℂ)^n) x y I (insert i J) := by
  have hj:i∉J:=fun hj=>(lt_irrefl i) (hJ i hj)
  unfold mixedActionTerm
  rw [LinearMap.smul_apply,map_smul,blockTensor_majorana_right,fockParity_monomial_apply_eigen x n hx,
    blockTensor_smul_left',majoranaMonomial_insert_min i J hJ,mul_apply_eq_comp,smul_smul,smul_smul,
    Finset.card_insert_of_notMem hj,show insert i J={i}∪J by simp,shuffleSign_union_right _ _ _ (by simp [hj]),
    shuffleSign_singleton_min_right i I hI,pow_succ]
  congr 1
  ring

theorem majoranaMixedWord_action_eigen (a b:ℂ) (x y:Reused.Fk (Fin d)) (n:ℕ) (hx:HasFockParity x n)
    (S:Finset (Fin (d+d))) :
    majoranaMixedWord a b (S.sort (·≤·)) (blockTensor x y)=
      ∑ I∈S.powerset,mixedActionTerm a (b*(-1:ℂ)^n) x y I (S\I) := by
  induction S using Finset.induction_on_min with
  | empty => simp [majoranaMixedWord,mixedActionTerm,shuffleSign,majoranaMonomial]
  | insert i S h ih =>
    have hi:i∉S:=fun hi=>(lt_irrefl i) (h i hi)
    rw [majoranaMixedWord_insert_min a b i S h,mul_apply_eq_comp,ih,map_sum,Finset.sum_powerset_insert hi]
    simp only [LinearMap.add_apply,Finset.sum_add_distrib]
    rw [add_comm (∑ I∈S.powerset,(a • majorana (d+d) (doubledLabelLeft i)) (mixedActionTerm a (b*(-1:ℂ)^n) x y I (S\I)))]
    congr 1
    · apply Finset.sum_congr rfl
      intro I hI
      have hs:=Finset.mem_powerset.mp hI
      have hni:i∉I:=fun hiI=>hi (hs hiI)
      have he:(insert i S)\I=insert i (S\I):=by
        ext j
        by_cases he:j=i
        · subst j; simp [hni]
        · simp [he]
      rw [he]
      exact mixedAction_right_step_eigen a b x y n hx i I (S\I) (fun j hj=>h j (hs hj)) (fun j hj=>h j (Finset.mem_sdiff.mp hj).1)
    · apply Finset.sum_congr rfl
      intro I hI
      have hs:=Finset.mem_powerset.mp hI
      have he:(insert i S)\insert i I=S\I:=by
        ext j
        by_cases he:j=i
        · subst j; simp [hi]
        · simp [he]
      rw [he]
      exact mixedAction_left_step a (b*(-1:ℂ)^n) x y i I (S\I) (fun j hj=>h j (hs hj)) (fun j hj=>h j (Finset.mem_sdiff.mp hj).1)

end
end YangEvenCuts
