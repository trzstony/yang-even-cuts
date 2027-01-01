import YangEvenCuts.MajoranaMultiLift
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
variable {d e:ℕ}

theorem multi_blockUnion_insert_right (S:Finset (Fin d)) (T:Finset (Fin e)) (i:Fin e) :
    insert (Fin.natAdd d i) (blockUnion S T)=blockUnion S (insert i T) := by
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [Finset.mem_insert,blockUnion_mem_left,castAdd_ne_natAdd,false_or]
  · intro j
    simp only [Finset.mem_insert,blockUnion_mem_right,Fin.natAdd_inj]

theorem multi_blockUnion_erase_right (S:Finset (Fin d)) (T:Finset (Fin e)) (i:Fin e) :
    (blockUnion S T).erase (Fin.natAdd d i)=blockUnion S (T.erase i) := by
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [Finset.mem_erase,blockUnion_mem_left]
    exact and_iff_right (castAdd_ne_natAdd j i)
  · intro j
    simp only [Finset.mem_erase,blockUnion_mem_right]
    rw [ne_eq,Fin.natAdd_inj]

theorem multi_sg_block_right (S:Finset (Fin d)) (T:Finset (Fin e)) (i:Fin e) :
    Reused.sg (Fin.natAdd d i) (blockUnion S T)=(-1:ℂ)^S.card*Reused.sg i T := by
  have he:=shuffleSign_blockUnion (∅:Finset (Fin d)) S (J:={i}) (L:=T)
  have hsingle:blockUnion (∅:Finset (Fin d)) ({i}:Finset (Fin e))={Fin.natAdd d i}:=by
    simp [blockUnion]
  rw [hsingle] at he
  simp only [shuffleSign_prod_sg,Finset.prod_singleton,Finset.prod_empty,Finset.card_singleton,
    one_mul] at he
  rw [mul_comm] at he
  exact he


theorem multiRightLift_ann (i:Fin e):multiRightLift (d:=d) (Reused.ann i)=Reused.ann (Fin.natAdd d i):=by
  ext z S
  rw [←blockUnion_split S]
  change (-1:ℂ)^(blockLeft (blockUnion (blockLeft S) (blockRight S))).card *
    Reused.ann i (multiRightSlice z (blockLeft (blockUnion (blockLeft S) (blockRight S)))) (blockRight (blockUnion (blockLeft S) (blockRight S)))=_
  rw [blockLeft_union,blockRight_union]
  simp only [Reused.ann_apply,blockUnion_mem_right]
  by_cases h:i∈blockRight S
  · simp [h]
  · rw [ite_eq_right h,ite_eq_right h,multi_blockUnion_insert_right,multi_sg_block_right]
    change (-1:ℂ)^(blockLeft S).card*(Reused.sg i (blockRight S)*z (blockUnion (blockLeft S) (insert i (blockRight S))))=_
    ring

theorem multiRightLift_cre (i:Fin e):multiRightLift (d:=d) (Reused.cre i)=Reused.cre (Fin.natAdd d i):=by
  ext z S
  rw [←blockUnion_split S]
  change (-1:ℂ)^(blockLeft (blockUnion (blockLeft S) (blockRight S))).card *
    Reused.cre i (multiRightSlice z (blockLeft (blockUnion (blockLeft S) (blockRight S)))) (blockRight (blockUnion (blockLeft S) (blockRight S)))=_
  rw [blockLeft_union,blockRight_union]
  simp only [Reused.cre_apply,blockUnion_mem_right]
  by_cases h:i∈blockRight S
  · rw [ite_eq_left h,ite_eq_left h,multi_blockUnion_erase_right,multi_sg_block_right]
    change (-1:ℂ)^(blockLeft S).card*(Reused.sg i ((blockRight S).erase i)*z (blockUnion (blockLeft S) ((blockRight S).erase i)))=_
    ring
  · simp [h]

theorem multiRightLift_add (A B:MajoranaOp e):
    multiRightLift (d:=d) (A+B)=multiRightLift A+multiRightLift B:=by
  ext z S
  change (-1:ℂ)^(blockLeft S).card*((A+B) (multiRightSlice z (blockLeft S))) (blockRight S)=_
  simp only [LinearMap.add_apply,PiLp.add_apply,mul_add]
  rfl

theorem multiRightLift_smul (c:ℂ) (A:MajoranaOp e):
    multiRightLift (d:=d) (c • A)=c • multiRightLift A:=by
  ext z S
  change (-1:ℂ)^(blockLeft S).card*((c • A) (multiRightSlice z (blockLeft S))) (blockRight S)=_
  simp only [LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul]
  change _=c*((-1:ℂ)^(blockLeft S).card*A (multiRightSlice z (blockLeft S)) (blockRight S))
  ring

theorem multiRightLift_sub (A B:MajoranaOp e):
    multiRightLift (d:=d) (A-B)=multiRightLift A-multiRightLift B:=by
  rw [sub_eq_add_neg,multiRightLift_add,←neg_one_smul ℂ B,multiRightLift_smul,neg_one_smul,sub_eq_add_neg]

theorem multiRightLift_zero : multiRightLift (d:=d) (0:MajoranaOp e)=0:=by
  ext z S
  change (-1:ℂ)^(blockLeft S).card*(0:MajoranaOp e) (multiRightSlice z (blockLeft S)) (blockRight S)=_
  simp

theorem multiRightLift_sum {ι:Type*} (s:Finset ι) (A:ι→MajoranaOp e):
    multiRightLift (d:=d) (∑ i∈s,A i)=∑ i∈s,multiRightLift (A i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [multiRightLift_zero]
  | insert i s hi ih=>rw [Finset.sum_insert hi,multiRightLift_add,ih,Finset.sum_insert hi]

def multiLabelRight (j:Fin (e+e)):Fin ((d+e)+(d+e)):=
  Fin.addCases (fun k=>Fin.castAdd (d+e) (Fin.natAdd d k)) (fun k=>Fin.natAdd (d+e) (Fin.natAdd d k)) j

theorem multiRightLift_majorana (j:Fin (e+e)):
    multiRightLift (d:=d) (majorana e j)=majorana (d+e) (multiLabelRight (d:=d) j):=by
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [multiLabelRight,Fin.addCases_left,majorana_left,majoranaPlus,Reused.star_ann,multiRightLift_add,multiRightLift_ann,multiRightLift_cre]
  · intro k
    simp only [multiLabelRight,Fin.addCases_right,majorana_right,majoranaMinus,Reused.star_ann,multiRightLift_smul,multiRightLift_sub,multiRightLift_ann,multiRightLift_cre]

end YangEvenCuts
