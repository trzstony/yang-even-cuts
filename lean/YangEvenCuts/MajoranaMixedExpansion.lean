import YangEvenCuts.MajoranaMixing

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem majoranaMonomial_insert_min (i:Fin (d+d)) (S:Finset (Fin (d+d))) (h:∀ j∈S,i<j) :
    majoranaMonomial (insert i S)=majorana d i*majoranaMonomial S := by
  unfold majoranaMonomial
  rw [Finset.sort_insert _ (fun j hj=>(h j hj).le) (fun hi=>(lt_irrefl i) (h i hi))]
  rfl

theorem majoranaMixedWord_insert_min (a b:ℂ) (i:Fin (d+d)) (S:Finset (Fin (d+d))) (h:∀ j∈S,i<j) :
    majoranaMixedWord a b ((insert i S).sort (·≤·))=
      (a • majorana (d+d) (doubledLabelLeft i)+b • majorana (d+d) (doubledLabelRight i))*
       majoranaMixedWord a b (S.sort (·≤·)) := by
  rw [Finset.sort_insert _ (fun j hj=>(h j hj).le) (fun hi=>(lt_irrefl i) (h i hi))]
  rfl

theorem shuffleSign_singleton_min_left (i:Fin (d+d)) (S:Finset (Fin (d+d))) (h:∀ j∈S,i<j) :
    shuffleSign {i} S=1 := by
  unfold shuffleSign
  have he:(({i}:Finset (Fin (d+d))).product S).filter (fun ij => ij.2 < ij.1)=∅:=by
    ext p
    rcases p with ⟨j,k⟩
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    rintro ⟨hp,hki⟩
    obtain ⟨hj,hk⟩:=Finset.mem_product.mp hp
    have hj':j=i:=Finset.mem_singleton.mp hj
    subst j
    exact (not_lt_of_ge (h k hk).le) hki
  rw [he,Finset.card_empty,pow_zero]

theorem shuffleSign_singleton_min_right (i:Fin (d+d)) (S:Finset (Fin (d+d))) (h:∀ j∈S,i<j) :
    shuffleSign S {i}=(-1:ℂ)^S.card := by
  have hd:Disjoint ({i}:Finset (Fin (d+d))) S:=by
    apply Finset.disjoint_left.mpr
    intro j hj hjS
    rw [Finset.mem_singleton.mp hj] at hjS
    exact (lt_irrefl i) (h i hjS)
  have hh:=shuffleSign_swap_mul {i} S hd
  rw [shuffleSign_singleton_min_left i S h,one_mul,Finset.card_singleton,one_mul] at hh
  exact hh

theorem blockTensor_smul_right' (a:ℂ) (x y:Reused.Fk (Fin d)) :
    blockTensor x (a • y)=a • blockTensor x y := by
  ext U
  rw [← blockUnion_split U,blockTensor_apply,PiLp.smul_apply,PiLp.smul_apply,blockTensor_apply]
  simp only [smul_eq_mul]
  ring

theorem fockParity_monomial_apply_even (x:Reused.Fk (Fin d)) (hx:IsEvenFock x) (I:Finset (Fin (d+d))) :
    fockParity d (majoranaMonomial I x)=(-1:ℂ)^I.card • majoranaMonomial I x := by
  have hh:=congrArg (fun A:MajoranaOp d=>A x) (fockParity_word (I.sort (·≤·)))
  simpa only [mul_apply_eq_comp,LinearMap.smul_apply,Finset.length_sort,majoranaMonomial,fockParity_even x hx] using hh

noncomputable def mixedActionTerm (a b:ℂ) (x y:Reused.Fk (Fin d))
    (I J:Finset (Fin (d+d))) : Reused.Fk (Fin (d+d)) :=
  (shuffleSign I J*a^I.card*b^J.card) • blockTensor (majoranaMonomial I x) (majoranaMonomial J y)

theorem mixedAction_left_step (a b:ℂ) (x y:Reused.Fk (Fin d)) (i:Fin (d+d))
    (I J:Finset (Fin (d+d))) (hI:∀ j∈I,i<j) (hJ:∀ j∈J,i<j) :
    (a • majorana (d+d) (doubledLabelLeft i)) (mixedActionTerm a b x y I J)=
      mixedActionTerm a b x y (insert i I) J := by
  have hi:i∉I:=fun hi=>(lt_irrefl i) (hI i hi)
  unfold mixedActionTerm
  rw [LinearMap.smul_apply,map_smul,blockTensor_majorana_left,majoranaMonomial_insert_min i I hI,
    mul_apply_eq_comp,smul_smul,Finset.card_insert_of_notMem hi,
    show insert i I={i}∪I by simp,shuffleSign_union_left _ _ _ (by simp [hi]),
    shuffleSign_singleton_min_left i J hJ,one_mul,pow_succ]
  congr 1
  ring

theorem mixedAction_right_step (a b:ℂ) (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x) (i:Fin (d+d))
    (I J:Finset (Fin (d+d))) (hI:∀ j∈I,i<j) (hJ:∀ j∈J,i<j) :
    (b • majorana (d+d) (doubledLabelRight i)) (mixedActionTerm a b x y I J)=
      mixedActionTerm a b x y I (insert i J) := by
  have hj:i∉J:=fun hj=>(lt_irrefl i) (hJ i hj)
  unfold mixedActionTerm
  rw [LinearMap.smul_apply,map_smul,blockTensor_majorana_right,fockParity_monomial_apply_even x hx,
    blockTensor_smul_left',majoranaMonomial_insert_min i J hJ,mul_apply_eq_comp,smul_smul,smul_smul,
    Finset.card_insert_of_notMem hj,show insert i J={i}∪J by simp,shuffleSign_union_right _ _ _ (by simp [hj]),
    shuffleSign_singleton_min_right i I hI,pow_succ]
  congr 1
  ring

theorem majoranaMixedWord_action (a b:ℂ) (x y:Reused.Fk (Fin d)) (hx:IsEvenFock x)
    (S:Finset (Fin (d+d))) :
    majoranaMixedWord a b (S.sort (·≤·)) (blockTensor x y)=
      ∑ I∈S.powerset,mixedActionTerm a b x y I (S\I) := by
  induction S using Finset.induction_on_min with
  | empty => simp [majoranaMixedWord,mixedActionTerm,shuffleSign,majoranaMonomial]
  | insert i S h ih =>
    have hi:i∉S:=fun hi=>(lt_irrefl i) (h i hi)
    rw [majoranaMixedWord_insert_min a b i S h,mul_apply_eq_comp,ih,map_sum,Finset.sum_powerset_insert hi]
    simp only [LinearMap.add_apply,Finset.sum_add_distrib]
    rw [add_comm (∑ I∈S.powerset,(a • majorana (d+d) (doubledLabelLeft i)) (mixedActionTerm a b x y I (S\I)))]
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
      exact mixedAction_right_step a b x y hx i I (S\I) (fun j hj=>h j (hs hj)) (fun j hj=>h j (Finset.mem_sdiff.mp hj).1)
    · apply Finset.sum_congr rfl
      intro I hI
      have hs:=Finset.mem_powerset.mp hI
      have he:(insert i S)\insert i I=S\I:=by
        ext j
        by_cases he:j=i
        · subst j; simp [hi]
        · simp [he]
      rw [he]
      exact mixedAction_left_step a b x y i I (S\I) (fun j hj=>h j (hs hj)) (fun j hj=>h j (Finset.mem_sdiff.mp hj).1)

end
end YangEvenCuts
