import YangEvenCuts.InverseGraphDegreeTwo
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseGraph_zero_of_vacuum_zero (K:Fin d→Fin d→ℂ) (f:Reused.Fk (Fin d)) (h0:f ∅=0)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp d) f=0):
    f=0:=by
  ext S
  have H:∀ k:ℕ,∀ T:Finset (Fin d),T.card=k→f T=0:=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      intro T hk
      by_cases hT:T=∅
      · subst T; exact h0
      · obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr hT
        let U:=T.erase i
        have hU:i∉U:=Finset.notMem_erase _ _
        have hIU:insert i U=T:=Finset.insert_erase hi
        have hcard:U.card<k:=by rw [Finset.card_erase_of_mem hi, hk]; exact Nat.sub_lt (hk ▸ Finset.card_pos.mpr ⟨i,hi⟩) (by decide)
        have H:=congrArg (fun x:Reused.Fk (Fin d)=>x U) (hK i)
        rw [LinearMap.add_apply,PiLp.add_apply,Reused.ann_apply,if_neg hU,hIU,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,PiLp.zero_apply] at H
        have Hsum:∑ j,(K i j • Reused.cre j) f U=0:=by
          apply Finset.sum_eq_zero
          intro j hj
          rw [LinearMap.smul_apply,PiLp.smul_apply,Reused.cre_apply]
          split_ifs with h
          · have hc:(U.erase j).card<k:=Finset.card_erase_le.trans_lt hcard
            rw [ih _ hc _ rfl,mul_zero,smul_zero]
          · simp
        rw [Hsum,add_zero] at H
        exact (mul_eq_zero.mp H).resolve_left (by unfold Reused.sg; exact pow_ne_zero _ (by norm_num))
  exact H S.card S rfl

theorem inverseGraph_unique (K:Fin d→Fin d→ℂ) (f g:Reused.Fk (Fin d)) (h0:f ∅=g ∅)
    (hf:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp d) f=0)
    (hg:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp d) g=0):
    f=g:=by
  apply sub_eq_zero.mp
  apply inverseGraph_zero_of_vacuum_zero K (f-g)
  · rw [PiLp.sub_apply,h0,sub_self]
  · intro i
    rw [map_sub,hf,hg,sub_self]

end YangEvenCuts
