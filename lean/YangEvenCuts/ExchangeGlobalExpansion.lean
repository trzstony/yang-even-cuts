import YangEvenCuts.ExchangeProductExpansion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def exchangeMaskWeight (w:ι→ℝ) (S T s M:Finset ι) : ℂ :=
  ∏ i∈s,if i∈M then exchangeSwitch w S T i else exchangeStay w S T i

theorem exchangeMaskWeight_insert_stay (w:ι→ℝ) (S T s M:Finset ι) (i:ι)
    (hi:i∉s) (hM:i∉M) :
    exchangeMaskWeight w S T (insert i s) M=
      exchangeStay w S T i*exchangeMaskWeight w S T s M := by
  unfold exchangeMaskWeight
  rw [Finset.prod_insert hi,if_neg hM]

theorem exchangeMaskWeight_insert_switch (w:ι→ℝ) (S T s M:Finset ι) (i:ι)
    (hi:i∉s) :
    exchangeMaskWeight w S T (insert i s) (insert i M)=
      exchangeSwitch w S T i*exchangeMaskWeight w (switchSet S T {i}) (switchSet T S {i}) s M := by
  unfold exchangeMaskWeight
  rw [Finset.prod_insert hi,if_pos (Finset.mem_insert_self _ _)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji:j≠i := fun he=>hi (he ▸ hj)
  simp [Finset.mem_insert,hji,exchangeStay_swap_invariance,exchangeSwitch_swap_invariance]

set_option backward.isDefEq.respectTransparency false in
theorem exchangeRotationWeighted_expand (w:ι→ℝ) (s:Finset ι) (x:CopyFock ι) (S T:Finset ι) :
    exchangeRotationWeighted w s x (S,T)=
      ∑ M∈s.powerset,exchangeMaskWeight w S T s M*x (switchSet S T M,switchSet T S M) := by
  induction s using Finset.induction_on generalizing S T with
  | empty => simp [exchangeRotationWeighted,Finset.noncommProd_empty,one_apply_eq_self,
      exchangeMaskWeight,switchSet_empty]
  | insert i s hi ih =>
    unfold exchangeRotationWeighted
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,mul_apply_eq_comp,singleExchange_as_sum]
    change exchangeStay w S T i*exchangeRotationWeighted w s x (S,T)+
      exchangeSwitch w S T i*exchangeRotationWeighted w s x (switchSet S T {i},switchSet T S {i})=_
    rw [ih,ih,Finset.mul_sum,Finset.mul_sum,Finset.sum_powerset_insert hi]
    congr 1
    · apply Finset.sum_congr rfl
      intro M hM
      rw [exchangeMaskWeight_insert_stay w S T s M i hi (fun hm=>hi ((Finset.mem_powerset.mp hM) hm))]
      ring
    · apply Finset.sum_congr rfl
      intro M hM
      have hn:i∉M := fun hm=>hi ((Finset.mem_powerset.mp hM) hm)
      have hd:Disjoint ({i}:Finset ι) M := by simp [hn]
      rw [exchangeMaskWeight_insert_switch w S T s M i hi,
        switchSet_disjoint_comp _ _ _ _ hd,switchSet_disjoint_comp _ _ _ _ hd,Finset.singleton_union]
      ring

end
end YangEvenCuts
