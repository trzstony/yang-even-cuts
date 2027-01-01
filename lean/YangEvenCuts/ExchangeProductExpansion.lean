import YangEvenCuts.ExchangeSwapSets

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def exchangeStay (w:ι→ℝ) (S T:Finset ι) (i:ι) : ℂ :=
  if i∈singleSet S T then ((w i/dilationG (w i):ℝ):ℂ) else 1

noncomputable def exchangeSwitch (w:ι→ℝ) (S T:Finset ι) (i:ι) : ℂ :=
  if i∈singleSet S T then (((dilationG (w i))⁻¹:ℝ):ℂ)*Reused.sg i (singleSet S T)*
    (if i∈S then -1 else 1) else 0

theorem singleExchange_as_sum (w:ι→ℝ) (i:ι) (x:CopyFock ι) (S T:Finset ι) :
    generalRotation (copyTransfer i) (w i/dilationG (w i)) (dilationG (w i))⁻¹ x (S,T)=
      exchangeStay w S T i*x (S,T)+exchangeSwitch w S T i*x
        (switchSet S T {i},switchSet T S {i}) := by
  rw [generalExchange_action]
  by_cases hs:i∈S <;> by_cases ht:i∈T
  · simp [exchangeStay,exchangeSwitch,singleSet,hs,ht]
  · obtain ⟨h₁,h₂⟩:=switchSet_singleton T S i ht hs
    rw [h₁,h₂]
    have hN : i∈singleSet S T := by simp [singleSet,hs,ht]
    simp [exchangeStay,exchangeSwitch,hN,hs,ht,← sg_singleSet,sg_erase_self]
    ring <;> simp
  · obtain ⟨h₁,h₂⟩:=switchSet_singleton S T i hs ht
    rw [h₁,h₂]
    have hN : i∈singleSet S T := by simp [singleSet,hs,ht]
    simp [exchangeStay,exchangeSwitch,hN,hs,ht,← sg_singleSet,sg_erase_self]
    ring <;> simp
  · simp [exchangeStay,exchangeSwitch,singleSet,hs,ht]

theorem exchangeStay_swap_invariance (w:ι→ℝ) (S T M:Finset ι) (i:ι) :
    exchangeStay w (switchSet S T M) (switchSet T S M) i=exchangeStay w S T i := by
  unfold exchangeStay
  rw [singleSet_switch_invariant]

theorem exchangeSwitch_swap_invariance (w:ι→ℝ) (S T M:Finset ι) (i:ι) (hi:i∉M) :
    exchangeSwitch w (switchSet S T M) (switchSet T S M) i=exchangeSwitch w S T i := by
  unfold exchangeSwitch
  simp only [singleSet_switch_invariant,switchSet_mem,hi,not_false_eq_true,true_and,false_and,or_false]

end
end YangEvenCuts
