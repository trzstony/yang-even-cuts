import YangEvenCuts.MajoranaMultiLift
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
variable {d e:ℕ}

noncomputable def multiWord (B:Fin (d+d)→MajoranaOp e) (S:Finset (Fin (d+d))):MajoranaOp e:=
  (S.sort (·≤·) |>.map B).prod

theorem multiWord_insert_min (B:Fin (d+d)→MajoranaOp e) (i:Fin (d+d)) (S:Finset (Fin (d+d))) (h:∀ j∈S,i < j):
    multiWord B (insert i S)=B i*multiWord B S:=by
  unfold multiWord
  rw [Finset.sort_insert _ (fun j hj=>(h j hj).le) (fun hi=>(lt_irrefl i) (h i hi)),List.map_cons,List.prod_cons]

noncomputable def multiMixedLabel (a:ℂ) (B:Fin (d+d)→MajoranaOp e) (j:Fin (d+d)):MajoranaOp (d+e):=
  a • majorana (d+e) (multiLabelLeft (e:=e) j)+multiRightLift (B j)

noncomputable def multiMixedTerm (a:ℂ) (B:Fin (d+d)→MajoranaOp e)
    (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)) (I J:Finset (Fin (d+d))):Reused.Fk (Fin (d+e)):=
  (shuffleSign I J*a^I.card) • blockTensor (majoranaMonomial I x) (multiWord B J y)

theorem multiMixed_left (a:ℂ) (B:Fin (d+d)→MajoranaOp e) (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e))
    (i:Fin (d+d)) (I J:Finset (Fin (d+d))) (hI:∀ j∈I,i < j) (hJ:∀ j∈J,i < j):
    (a • majorana (d+e) (multiLabelLeft (e:=e) i)) (multiMixedTerm a B x y I J)=multiMixedTerm a B x y (insert i I) J:=by
  have hi:i∉I:=fun hi=>(lt_irrefl i) (hI i hi)
  unfold multiMixedTerm
  rw [LinearMap.smul_apply,map_smul,multiTensor_majorana_left,majoranaMonomial_insert_min i I hI,
    mul_apply_eq_comp,smul_smul,Finset.card_insert_of_notMem hi,
    show insert i I={i}∪I by simp,shuffleSign_union_left _ _ _ (by simp [hi]),
    shuffleSign_singleton_min_left i J hJ,one_mul,pow_succ]
  congr 1
  ring

theorem multiMixed_right (a:ℂ) (B:Fin (d+d)→MajoranaOp e) (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e))
    (hx:IsEvenFock x) (i:Fin (d+d)) (I J:Finset (Fin (d+d))) (hI:∀ j∈I,i < j) (hJ:∀ j∈J,i < j):
    multiRightLift (B i) (multiMixedTerm a B x y I J)=multiMixedTerm a B x y I (insert i J):=by
  have hj:i∉J:=fun hj=>(lt_irrefl i) (hJ i hj)
  unfold multiMixedTerm
  rw [map_smul,multiRightLift_tensor,fockParity_monomial_apply_even x hx,
    multiTensor_smul_left,multiWord_insert_min B i J hJ,mul_apply_eq_comp,smul_smul,
    show insert i J={i}∪J by simp,shuffleSign_union_right _ _ _ (by simp [hj]),
    shuffleSign_singleton_min_right i I hI]
  congr 1
  ring

theorem multiMixed_action (a:ℂ) (B:Fin (d+d)→MajoranaOp e) (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e))
    (hx:IsEvenFock x) (S:Finset (Fin (d+d))):
    multiWord (multiMixedLabel a B) S (blockTensor x y)=∑ I∈S.powerset,multiMixedTerm a B x y I (S\I):=by
  induction S using Finset.induction_on_min with
  | empty => simp [multiWord,multiMixedTerm,shuffleSign,majoranaMonomial,majoranaWord]
  | insert i S h ih =>
    have hi:i∉S:=fun hi=>(lt_irrefl i) (h i hi)
    rw [multiWord_insert_min _ i S h,mul_apply_eq_comp,ih,map_sum,Finset.sum_powerset_insert hi]
    simp only [multiMixedLabel,LinearMap.add_apply,Finset.sum_add_distrib]
    rw [add_comm (∑ I∈S.powerset,(a • majorana (d+e) (multiLabelLeft (e:=e) i)) (multiMixedTerm a B x y I (S\I)))]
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
      exact multiMixed_right a B x y hx i I (S\I) (fun j hj=>h j (hs hj)) (fun j hj=>h j (Finset.mem_sdiff.mp hj).1)
    · apply Finset.sum_congr rfl
      intro I hI
      have hs:=Finset.mem_powerset.mp hI
      have he:(insert i S)\insert i I=S\I:=by
        ext j
        by_cases he:j=i
        · subst j; simp [hi]
        · simp [he]
      rw [he]
      exact multiMixed_left a B x y i I (S\I) (fun j hj=>h j (hs hj)) (fun j hj=>h j (Finset.mem_sdiff.mp hj).1)

end YangEvenCuts
