import YangEvenCuts.InverseGaugeParity
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverse_exchange_phase_cancel {d:ℕ} (K I J:Finset (Fin d))
    (hKI:Disjoint K I) (hKJ:Disjoint K J) (h:Even (I.card+J.card)):
    rotationGaugePhase (K∪I).card*rotationGaugePhase (K∪J).card*(-1:ℂ)^(I\J).card*
      shuffleSign (singleSet I J) (singleSet I J)=1:=by
  let i:=(I\J).card
  let j:=(J\I).card
  let k:=(I∩J).card
  have hI:I.card=k+i:=by
    unfold k i
    rw [←Finset.card_union_of_disjoint (s:=I∩J) (t:=I\J) (by
      exact Finset.disjoint_left.mpr (fun a ha hb=>(Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2))]
    congr 1
    ext a
    simp <;> tauto
  have hJ:J.card=k+j:=by
    unfold k j
    rw [←Finset.card_union_of_disjoint (s:=I∩J) (t:=J\I) (by
      exact Finset.disjoint_left.mpr (fun a ha hb=>(Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).1))]
    congr 1
    ext a
    simp
    tauto
  have hij:Even (i+j):=by rw [Nat.even_iff] at h ⊢; omega
  have hM:(singleSet I J).card=i+j:=by
    unfold singleSet i j
    rw [Finset.card_union_of_disjoint (by
      exact Finset.disjoint_left.mpr (fun a ha hb=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1))]
  have hG:rotationGaugePhase (singleSet I J).card=shuffleSign (singleSet I J) (singleSet I J):=by
    obtain ⟨v,hv⟩:=hij
    have hM':(singleSet I J).card=2*v:=by omega
    rw [shuffleSign_self_choose,hM',inverse_rotationGauge_even]
    have H:=neg_one_even_choose_add v
    rw [pow_add] at H
    have hh:(-1:ℂ)^v*(-1:ℂ)^v=1:=by rw [←pow_add]; exact inverse_neg_pow_even _ ⟨v,rfl⟩
    calc
      _=((-1:ℂ)^((2*v).choose 2)*(-1:ℂ)^v)*(-1:ℂ)^v:=by rw [H,one_mul]
      _=_:=by rw [mul_assoc,hh,mul_one]
  rw [Finset.card_union_of_disjoint hKI,Finset.card_union_of_disjoint hKJ,inverse_rotationGauge_common _ _ _ h,hI,hJ,
    inverse_rotationGauge_common k i j hij]
  change rotationGaugePhase i*rotationGaugePhase j*(-1:ℂ)^i*shuffleSign (singleSet I J) (singleSet I J)=1
  rw [inverse_rotationGauge_switch i j hij,←hM,hG,shuffleSign_sq]

theorem inverse_exchangeMaskWeight_return {d:ℕ} (w:Fin d→ℝ) (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) (he:Even (I.card+J.card)) :
    (rotationGaugePhase (K∪I).card*rotationGaugePhase (K∪J).card)*
      exchangeMaskWeight w (K∪I) (L∪J) Finset.univ (singleSet I J)=
      unsignedMaskWeight w (K∪I) (L∪J) (singleSet I J)*
        (removalPairSign K I J*removalPairSign L I J):=by
  have hm : singleSet I J⊆singleSet (K∪I) (L∪J) := by
    rw [removalLabel_singleSet K L I J h]
    exact Finset.subset_union_left
  rw [exchangeMaskWeight_signed _ _ _ _ hm,removalLabel_switch_orientation K L I J h,
    removalLabel_singleSet K L I J h,shuffleSign_union_right _ _ _ (removalLabel_switch_disjoint K L I J h)]
  have hcancel:=inverse_exchange_phase_cancel K I J h.1 h.2.1 he
  have hM:Even (singleSet I J).card:=by
    have h₁:=Finset.card_sdiff_add_card_inter I J
    have h₂:=Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm J I] at h₂
    unfold singleSet
    rw [Finset.card_union_of_disjoint (by exact Finset.disjoint_left.mpr (fun a ha hb=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1))]
    rw [Nat.even_iff] at he ⊢
    omega
  rw [removalPairSigns_symmDiff,shuffleSign_swap _ _ (removalLabel_switch_disjoint K L I J h)]
  rw [inverse_neg_pow_even _ (hM.mul_right _),one_mul]
  change _=unsignedMaskWeight w (K∪I) (L∪J) (singleSet I J)*shuffleSign (singleSet K L) (singleSet I J)
  calc
    _ = (rotationGaugePhase (K∪I).card*rotationGaugePhase (K∪J).card*(-1:ℂ)^(I\J).card*
        shuffleSign (singleSet I J) (singleSet I J))*(unsignedMaskWeight w (K∪I) (L∪J) (singleSet I J)*
          shuffleSign (singleSet K L) (singleSet I J)):=by ring
    _ = _:=by rw [hcancel,one_mul]

theorem inverse_removalLabel_signed_weight_eq {d:ℕ} (w:Fin d→ℝ) (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) (he:Even (I.card+J.card)):
    (fockWeight (exchangeA w) K*fockWeight (exchangeA w) L*
      fockWeight (exchangeB w) I*fockWeight (exchangeB w) J)*
      (removalPairSign K I J*removalPairSign L I J)=
      (rotationGaugePhase (K∪I).card*rotationGaugePhase (K∪J).card)*
        exchangeMaskWeight w (K∪I) (L∪J) Finset.univ (singleSet I J)*
        doubleMaskWeight w (I∩J) ((K∪I)∩(L∪J)):=by
  rw [removalLabelWeight_eq w K L I J h,inverse_exchangeMaskWeight_return w K L I J h he]
  ring

end YangEvenCuts
