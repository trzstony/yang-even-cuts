import YangEvenCuts.InverseGraphDegreeTwo
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseGraph_cre_coeff (c:Fin d→ℂ) (f:Reused.Fk (Fin d)) (S:Finset (Fin d)):
    (∑ i,c i • Reused.cre i : MajoranaOp d) f S=
      ∑ j∈S,c j*Reused.sg j S*f (S.erase j):=by
  rw [LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  have he:(Finset.univ:Finset (Fin d)).filter (fun j=>j∈S)=S:=by simp
  rw [←he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [LinearMap.smul_apply,PiLp.smul_apply,Reused.cre_apply,smul_eq_mul]
  by_cases h:j∈S <;> simp [h,mul_assoc,sg_erase_self]

theorem inverseGraph_recurrence (K:Fin d→Fin d→ℂ) (f:Reused.Fk (Fin d))
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp d) f=0)
    (S:Finset (Fin d)) (i:Fin d) (hi:i∈S):
    Reused.sg i (S.erase i)*f S= -(∑ j∈S.erase i,K i j*Reused.sg j (S.erase i)*f ((S.erase i).erase j)):=by
  have H:=congrArg (fun x:Reused.Fk (Fin d)=>x (S.erase i)) (hK i)
  rw [LinearMap.add_apply,PiLp.add_apply,Reused.ann_apply,if_neg (Finset.notMem_erase _ _),Finset.insert_erase hi,
      inverseGraph_cre_coeff,PiLp.zero_apply] at H
  exact eq_neg_of_add_eq_zero_left H

theorem inverseGraph_minimal_sign (S:Finset (Fin d)) (hS:S.Nonempty):
    let i:=S.min' hS
    Reused.sg i (S.erase i)=1:=by
  dsimp only
  unfold Reused.sg
  have h:(S.erase (S.min' hS)).filter (fun j=> j<S.min' hS)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hjS:=Finset.mem_of_mem_erase ((Finset.mem_filter.mp hj).1)
    exact (not_lt_of_ge (Finset.min'_le _ _ hjS)) (Finset.mem_filter.mp hj).2
  rw [h,Finset.card_empty,pow_zero]

theorem inverseGraph_min_recurrence (K:Fin d→Fin d→ℂ) (f:Reused.Fk (Fin d))
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp d) f=0)
    (S:Finset (Fin d)) (hS:S.Nonempty):
    let i:=S.min' hS
    f S= -(∑ j∈S.erase i,K i j*Reused.sg j (S.erase i)*f ((S.erase i).erase j)):=by
  dsimp only
  have H:=inverseGraph_recurrence K f hK S (S.min' hS) (Finset.min'_mem _ _)
  rw [inverseGraph_minimal_sign S hS,one_mul] at H
  exact H

end YangEvenCuts
