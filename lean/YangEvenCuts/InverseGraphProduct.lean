import YangEvenCuts.InversePairSet
import YangEvenCuts.InversePairedProduct
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseRegular_pair_coeff (b:Fin n→ℝ) (K:Fin (2*n)→Fin (2*n)→ℂ) (f:PlaneFock n)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp (2*n)) f=0)
    (hform:∀ i j,K i j= -skewOfForm (inversePairForm b) i j) (I:Finset (Fin n)):
    f (pairCoords I)=f ∅*(∏ i∈I,(b i:ℂ)):=by
  have H:∀ k:ℕ,∀ J:Finset (Fin n),J.card=k→f (pairCoords J)=f ∅*(∏ i∈J,(b i:ℂ)):=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      intro J hJ
      by_cases hJ0:J=∅
      · subst J; rw [inversePairCoords_empty,Finset.prod_empty,mul_one]
      · have hne:J.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hJ0
        let p:=J.min' hne
        have hp:p∈J:=Finset.min'_mem _ _
        obtain ⟨hS,hmin⟩:=inversePairCoords_min J hne
        have hh:=inverseGraph_even_min b K f hK hform (pairCoords J) hS p hmin
        rw [if_pos (odd_mem_pairCoords.mpr hp),inversePairCoords_erase] at hh
        have hlt:(J.erase p).card< k:=by rw [Finset.card_erase_of_mem hp,←hJ]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨p,hp⟩) (by decide)
        rw [hh,ih _ hlt _ rfl]
        rw [←Finset.insert_erase hp,Finset.prod_insert (Finset.notMem_erase _ _)]
        rw [Finset.erase_insert (Finset.notMem_erase _ _)]
        ring
  exact H I.card I rfl

theorem inverseRegular_unpaired_zero (b:Fin n→ℝ) (K:Fin (2*n)→Fin (2*n)→ℂ) (f:PlaneFock n)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp (2*n)) f=0)
    (hform:∀ i j,K i j= -skewOfForm (inversePairForm b) i j) (S:Finset (Fin (2*n)))
    (hS:∀ I:Finset (Fin n),pairCoords I≠S):f S=0:=by
  have H:∀ k:ℕ,∀ T:Finset (Fin (2*n)),T.card=k→(∀ I:Finset (Fin n),pairCoords I≠T)→f T=0:=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      intro T hk hT
      have hne:T.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (fun h=>hT ∅ (by rw [h,inversePairCoords_empty]))
      let i:=T.min' hne
      let p:=inversePlaneOf i
      have hi:i∈T:=Finset.min'_mem _ _
      rcases inverseCoord_cases i with h|h
      · have H:=inverseGraph_even_min b K f hK hform T hne p h
        by_cases hp:oddCoord p∈T
        · rw [if_pos hp] at H
          let U:=((T.erase (evenCoord p)).erase (oddCoord p))
          have hime:evenCoord p∈T:=h ▸ hi
          have hc:(T.erase (evenCoord p)).card< k:=by rw [Finset.card_erase_of_mem hime,←hk]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨_,hime⟩) (by decide)
          have hc':U.card< k:=Finset.card_erase_le.trans_lt hc
          have hu:∀ I:Finset (Fin n),pairCoords I≠U:=by
            intro I he
            apply hT (insert p I)
            rw [inversePairCoords_insert,he]
            have hj:oddCoord p∈T.erase (evenCoord p):=Finset.mem_erase.mpr ⟨(even_ne_odd p p).symm,hp⟩
            unfold U
            rw [Finset.insert_erase hj,Finset.insert_erase hime]
          rw [H,ih _ hc' U rfl hu,mul_zero]
        · rwa [if_neg hp] at H
      · exact inverseGraph_odd_min_zero b K f hK hform T hne p h
  exact H S.card S rfl hS

noncomputable def inverseRegularProduct (b:Fin n→ℝ):PlaneFock n:=
  ∑ I:Finset (Fin n),((∏ i∈I,(b i:ℂ))) • fockDelta (pairCoords I)

theorem inverseRegularProduct_at (b:Fin n→ℝ) (I:Finset (Fin n)):
    inverseRegularProduct b (pairCoords I)=∏ i∈I,(b i:ℂ):=by
  classical
  unfold inverseRegularProduct
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single I]
  · simp [PiLp.smul_apply,fockDelta_apply]
  · intro J hJ hJI
    simp [PiLp.smul_apply,fockDelta_apply,show pairCoords I≠pairCoords J from fun h=>hJI ((pairCoords_injective n h).symm)]
  · simp

theorem inverseRegularProduct_zero (b:Fin n→ℝ) (S:Finset (Fin (2*n))) (hS:∀ I:Finset (Fin n),pairCoords I≠S):
    inverseRegularProduct b S=0:=by
  unfold inverseRegularProduct
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro I hI
  simp [PiLp.smul_apply,fockDelta_apply,Ne.symm (hS I)]

theorem inverseRegular_graph_product (b:Fin n→ℝ) (K:Fin (2*n)→Fin (2*n)→ℂ) (f:PlaneFock n)
    (hK:∀ i,(Reused.ann i+∑ j,K i j • Reused.cre j : MajoranaOp (2*n)) f=0)
    (hform:∀ i j,K i j= -skewOfForm (inversePairForm b) i j):
    f=f ∅ • inverseRegularProduct b:=by
  ext S
  by_cases h:∃ I:Finset (Fin n),pairCoords I=S
  · obtain ⟨I,rfl⟩:=h
    rw [PiLp.smul_apply,inverseRegularProduct_at,inverseRegular_pair_coeff b K f hK hform I,smul_eq_mul]
  · push_neg at h
    rw [PiLp.smul_apply,inverseRegularProduct_zero b S h,inverseRegular_unpaired_zero b K f hK hform S h,smul_zero]

end YangEvenCuts
