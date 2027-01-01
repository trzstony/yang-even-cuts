import YangEvenCuts.InverseVacuumGraph
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseGraph_cre_singleton (c:Fin d→ℂ) (f:Reused.Fk (Fin d)) (j:Fin d):
    (∑ i,c i • Reused.cre i : MajoranaOp d) f {j}=c j*f ∅:=by
  rw [LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single j]
  · simp [LinearMap.smul_apply,PiLp.smul_apply,Reused.cre_apply,Reused.sg]
  · intro i _ h
    simp [LinearMap.smul_apply,PiLp.smul_apply,Reused.cre_apply,h]
  · simp

theorem inverseGraph_degreeTwo (f:Reused.Fk (Fin d)) (K:Fin d→Fin d→ℂ) (h0:f ∅≠0)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp d) f=0):
    ∀ i j, (if i=j then 0 else Reused.sg i {j}*f {i,j})= -(K i j*f ∅) :=by
  intro i j
  have H:=congrArg (fun x:Reused.Fk (Fin d)=>x {j}) (hK i)
  rw [LinearMap.add_apply,PiLp.add_apply,inverseGraph_cre_singleton,PiLp.zero_apply] at H
  rw [Reused.ann_apply] at H
  by_cases hij:i=j
  · subst j; simpa using eq_neg_of_add_eq_zero_left H
  · simpa [hij,Finset.mem_singleton] using eq_neg_of_add_eq_zero_left H

theorem inverseGraph_skew (f:Reused.Fk (Fin d)) (K:Fin d→Fin d→ℂ) (h0:f ∅≠0)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp d) f=0):
    ∀ i j,K i j= -K j i:=by
  have he:=inverseGraph_degreeTwo f K h0 hK
  intro i j
  by_cases hij:i=j
  · subst j
    have hh:=he i i
    simp only [if_true,zero_eq_neg, mul_eq_zero] at hh
    have :K i i=0:=hh.resolve_right h0
    simp [this]
  · have H1:=he i j
    have H2:=he j i
    rw [if_neg hij] at H1
    rw [if_neg (Ne.symm hij)] at H2
    have hsg:Reused.sg i {j}= -(Reused.sg j {i}):=by
      unfold Reused.sg
      by_cases h : i < j
      · simp [Finset.filter_singleton,h,not_lt_of_ge h.le]
      · have h' : j < i :=lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hij)
        simp [Finset.filter_singleton,h,h']
    rw [hsg,neg_mul,show ({i,j}:Finset (Fin d))={j,i} by ext k; simp [or_comm],H2] at H1
    apply mul_right_cancel₀ h0
    rw [neg_mul]
    linear_combination H1

end YangEvenCuts
