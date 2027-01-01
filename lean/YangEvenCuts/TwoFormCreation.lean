import YangEvenCuts.GradedWedgeAlgebra
import YangEvenCuts.TwoFormPolarization

/-! The adjoint of the actual two-form annihilator is exterior
multiplication by that very form on every grade. -/
namespace YangEvenCuts
open scoped BigOperators

theorem gradeEmbed_add {d k:ℕ} (x y:Form d k) :
    gradeEmbed (x+y)=gradeEmbed x+gradeEmbed y := by
  ext S
  rw [gradeEmbed_at,PiLp.add_apply,gradeEmbed_at,gradeEmbed_at]
  split_ifs <;> simp

theorem gradeEmbed_smul {d k:ℕ} (a:ℂ) (x:Form d k) :
    gradeEmbed (a • x)=a • gradeEmbed x := by
  ext S
  rw [gradeEmbed_at,PiLp.smul_apply,gradeEmbed_at]
  split_ifs <;> simp

theorem gradeEmbed_zero {d k:ℕ} : gradeEmbed (0:Form d k)=0 := by
  ext S
  rw [gradeEmbed_at,PiLp.zero_apply]
  split_ifs <;> rfl

theorem wedge_zero_left {d k l:ℕ} (v:Form d l) : wedge (0:Form d k) v=0 := by
  have h := wedge_smul_left 0 (0:Form d k) v
  simpa using h

theorem wedge_sum_left {d k l:ℕ} {ι:Type*} (s:Finset ι) (f:ι→Form d k) (v:Form d l) :
    wedge (∑ i∈s,f i) v=∑ i∈s,wedge (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedge_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi,wedge_add_left,ih,Finset.sum_insert hi]

theorem gradeEmbed_sum {d k:ℕ} {ι:Type*} (s:Finset ι) (f:ι→Form d k) :
    gradeEmbed (∑ i∈s,f i)=∑ i∈s,gradeEmbed (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradeEmbed_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,gradeEmbed_add,ih,Finset.sum_insert hi]

theorem twoFormLower_sum {n:ℕ} {ι:Type*} (s:Finset ι) (f:ι→Form (2*n) 2) :
    twoFormLower (∑ i∈s,f i)=∑ i∈s,twoFormLower (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twoFormLower_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,twoFormLower_add,ih,Finset.sum_insert hi]

theorem frameAnn_standard {n:ℕ} (a:Fin (2*n)) :
    frameAnn (standardFrame (2*n)) a=Reused.ann a := by
  classical
  unfold frameAnn
  rw [Finset.sum_eq_single a]
  · simp [standardFrame,detBasis]
  · intro i _ h
    simp [standardFrame,detBasis,show singletonIndex i ≠ singletonIndex a from fun he => h (singletonIndex_injective _ he)]
  · simp

theorem wedge_singleton_pair {d:ℕ} (i j:Fin d) (h:i<j) :
    wedge (detBasis (singletonIndex i)) (detBasis (singletonIndex j))=detBasis (twoIndex i j h.ne) := by
  funext K
  rw [wedge_detBasis_coeff]
  have hd : Disjoint (singletonIndex i).val (singletonIndex j).val := by simp [singletonIndex,h.ne]
  have he : (singletonIndex i).val∪(singletonIndex j).val=(twoIndex i j h.ne).val := by
    simp [singletonIndex,twoIndex]
  have hs : shuffleSign (singletonIndex i).val (singletonIndex j).val=1 := by
    simp [singletonIndex,shuffleSign,Finset.filter_singleton,not_lt_of_ge h.le]
  rw [he,hs]
  unfold detBasis
  by_cases hK:K=twoIndex i j h.ne
  · subst K; simp [hd]
  · have hne:(twoIndex i j h.ne).val≠K.val := fun he => hK (Subtype.ext he.symm)
    simp [hne,hK]

theorem twoFormLower_basis {n:ℕ} (i j:Fin (2*n)) (h:i<j) :
    twoFormLower (detBasis (twoIndex i j h.ne))=Reused.ann j*Reused.ann i := by
  rw [← wedge_singleton_pair i j h]
  change twoFormLower (wedge ((standardFrame (2*n)).vec i) ((standardFrame (2*n)).vec j))=_
  rw [twoFormLower_wedge,frameAnn_standard,frameAnn_standard]

theorem twoForm_creation_basis {n k:ℕ} (I:DetIndex (2*n) 2) (v:Form (2*n) k) :
    (star (twoFormLower (detBasis I))) (gradeEmbed v)=gradeEmbed (wedge (detBasis I) v) := by
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp I.property
  have aux (i j:Fin (2*n)) (h:i<j) (hI:I.val={i,j}) :
      (star (twoFormLower (detBasis I))) (gradeEmbed v)=gradeEmbed (wedge (detBasis I) v) := by
    have hI' : I=twoIndex i j h.ne := Subtype.ext hI
    rw [hI',twoFormLower_basis i j h,star_mul,Reused.star_ann,Reused.star_ann,mul_apply_eq_comp,
      gradeEmbed_creation,gradeEmbed_creation,← wedge_singleton_pair i j h]
    have ha := wedge_assoc_regrade (detBasis (singletonIndex i)) (detBasis (singletonIndex j)) v
    have hh := congrArg (fun q:Form (2*n) (1+(1+k)) => gradeEmbed q) ha
    rw [gradeEmbed_regrade] at hh
    exact hh.symm
  rcases lt_or_gt_of_ne hab with h|h
  · exact aux a b h he
  · exact aux b a h (he.trans (Finset.pair_comm _ _))

theorem detBasis_expansion {d k:ℕ} (v:Form d k) :
    v=∑ I:DetIndex d k,v I • detBasis I := by
  classical
  funext J
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,detBasis]
  rw [Finset.sum_eq_single J]
  · simp
  · intro I _ h; simp [Ne.symm h]
  · simp

/-- All coefficients and all grades, with no normal-form assumption. -/
theorem twoForm_creation_grade {n k:ℕ} (w:Form (2*n) 2) (v:Form (2*n) k) :
    (star (twoFormLower w)) (gradeEmbed v)=gradeEmbed (wedge w v) := by
  rw [detBasis_expansion w,twoFormLower_sum,wedge_sum_left,gradeEmbed_sum,star_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl; intro I _
  rw [twoFormLower_smul,star_smul,star_star,LinearMap.smul_apply,wedge_smul_left,gradeEmbed_smul,twoForm_creation_basis]

#print axioms twoForm_creation_grade
end YangEvenCuts
