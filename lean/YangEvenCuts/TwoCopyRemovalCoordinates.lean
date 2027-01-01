import YangEvenCuts.TwoCopySubsetExp
import YangEvenCuts.TwoCopyOccupation

namespace YangEvenCuts
open scoped BigOperators Matrix Kronecker
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

theorem ann_coordMatrix (i:ι) (S T:Finset ι) :
    coordMatrix (Reused.ann i) S T =
      if i∉S ∧ T=insert i S then Reused.sg i S else 0 := by
  have h := congrArg (fun v:Reused.Fk ι=>v S)
    (coordMatrix_apply (Reused.ann i) (EuclideanSpace.single T 1))
  change ((coordMatrix (Reused.ann i))*ᵥ (WithLp.ofLp (EuclideanSpace.single T 1))) S = _ at h
  rw [Reused.ann_apply] at h
  simp only [EuclideanSpace.single,WithLp.ofLp_toLp,Matrix.mulVec_single, mul_one, PiLp.single_apply] at h
  by_cases hi:i∈S <;> by_cases hT:T=insert i S <;> simp [hi,hT,eq_comm] at h ⊢ <;> exact h

theorem copyAnn_apply (i:ι) (x:CopyFock ι) (S T:Finset ι) :
    copyAnn i x (S,T)= if i∉S ∧ i∉T then
      Reused.sg i S * Reused.sg i T * x (insert i S,insert i T) else 0 := by
  unfold copyAnn tensorOp
  change ((coordMatrix (Reused.ann i) ⊗ₖ coordMatrix (Reused.ann i))*ᵥ WithLp.ofLp x) (S,T)=_
  simp only [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,ann_coordMatrix]
  by_cases hs:i∈S <;> by_cases ht:i∈T
  · simp [hs,ht]
  · simp [hs,ht]
  · simp [hs,ht]
  · simp only [hs,ht,not_false_eq_true,true_and,and_self,if_true]
    rw [Finset.sum_eq_single (insert i S,insert i T)]
    · simp
    · intro p hp hne
      by_cases hS:p.1=insert i S
      · have hT:p.2≠insert i T := fun hT=>hne (Prod.ext hS hT)
        simp [hT]
      · simp [hS]
    · simp

noncomputable def removalPairSign (K S T:Finset ι) : ℂ :=
  ∏ i∈K,Reused.sg i S*Reused.sg i T

theorem removalPairSign_insert (K S T:Finset ι) (i:ι) (hi:i∉K) :
    removalPairSign (insert i K) S T=Reused.sg i S*Reused.sg i T*removalPairSign K S T := by
  exact Finset.prod_insert hi

theorem removalPairSign_insert_both (K S T:Finset ι) (i:ι) (hs:i∉S) (ht:i∉T) :
    removalPairSign K (insert i S) (insert i T)=removalPairSign K S T := by
  unfold removalPairSign
  apply Finset.prod_congr rfl
  intro j hj
  rw [Reused.sg_insert hs,Reused.sg_insert ht]
  split_ifs <;> ring

set_option backward.isDefEq.respectTransparency false in
theorem copyRemovalProduct_apply (w:ι→ℝ) (K S T:Finset ι) (x:CopyFock ι) :
    commutingProduct (fun i=>(w i:ℂ) • copyAnn i) (copyAnn_scaled_comm w) K x (S,T)=
      if Disjoint K S ∧ Disjoint K T then
        fockWeight w K*removalPairSign K S T*x (K∪S,K∪T) else 0 := by
  induction K using Finset.induction_on generalizing S T with
  | empty => simp [commutingProduct,Finset.noncommProd_empty,one_apply_eq_self,fockWeight,removalPairSign]
  | insert i K hi ih =>
    rw [commutingProduct_insert _ _ _ _ hi, mul_apply_eq_comp]
    simp only [LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,copyAnn_apply]
    by_cases hs:i∈S
    · simp [hs,Finset.disjoint_insert_left]
    by_cases ht:i∈T
    · simp [ht,Finset.disjoint_insert_left]
    simp only [hs,ht,not_false_eq_true,and_self,if_true,ih,Finset.disjoint_insert_left,
      true_and,Finset.disjoint_insert_right,hi]
    rw [fockWeight_insert _ _ _ hi,removalPairSign_insert _ _ _ _ hi,
      removalPairSign_insert_both _ _ _ _ hs ht]
    have eS:K∪insert i S=insert i K∪S := by ext j; simp [or_left_comm]
    have eT:K∪insert i T=insert i K∪T := by ext j; simp [or_left_comm]
    rw [eS,eT]
    split_ifs <;> ring

end
end YangEvenCuts
