import YangEvenCuts.InverseGraphDegreeTwo
import YangEvenCuts.SkewFrame
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {d:ℕ}

noncomputable def inverseGraphForm (f:Reused.Fk (Fin d)):Form d 2:=fun I=>f I.val/f ∅

theorem inverseGraphForm_skew (K:Fin d→Fin d→ℂ) (f:Reused.Fk (Fin d)) (h0:f ∅≠0)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp d) f=0):
    ∀ i j,K i j= -skewOfForm (inverseGraphForm f) i j:=by
  have H:=inverseGraph_degreeTwo f K h0 hK
  have Hsk:=inverseGraph_skew f K h0 hK
  intro i j
  rcases lt_trichotomy i j with h|h|h
  · have he:=H i j
    rw [if_neg h.ne] at he
    have hsign:Reused.sg i {j}=1:=by simp [Reused.sg,Finset.filter_singleton,not_lt_of_ge h.le]
    rw [hsign,one_mul] at he
    rw [skewOfForm,dif_pos h,inverseGraphForm]
    change K i j= -(f {i,j}/f ∅)
    apply mul_right_cancel₀ h0
    rw [neg_mul,div_mul_cancel₀ _ h0]
    linear_combination he
  · subst j
    have hh:=Hsk i i
    have hz:K i i=0:=by linear_combination hh/2
    simp [skewOfForm,hz]
  · have he:=H j i
    rw [if_neg h.ne] at he
    have hsign:Reused.sg j {i}=1:=by simp [Reused.sg,Finset.filter_singleton,not_lt_of_ge h.le]
    rw [hsign,one_mul] at he
    rw [skewOfForm,dif_neg h.not_gt,dif_pos h,inverseGraphForm,neg_neg]
    change K i j=f {j,i}/f ∅
    rw [Hsk i j]
    apply mul_right_cancel₀ h0
    rw [neg_mul,div_mul_cancel₀ _ h0]
    linear_combination -he

end YangEvenCuts
