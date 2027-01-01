import YangEvenCuts.ExchangeMaskWeights

namespace YangEvenCuts

theorem removalLabel_singleSet {d:ℕ} (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) :
    singleSet (K∪I) (L∪J)=singleSet I J∪singleSet K L := by
  ext i
  have hh := (removalLabels_pointwise _).mp h i
  simp only [singleSet,Finset.mem_union,Finset.mem_sdiff] at *
  tauto

theorem removalLabel_switch_orientation {d:ℕ} (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) :
    singleSet I J∩(K∪I)=I\J := by
  ext i
  have hh := (removalLabels_pointwise _).mp h i
  simp only [singleSet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at *
  tauto

theorem removalLabel_switch_disjoint {d:ℕ} (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) :
    Disjoint (singleSet I J) (singleSet K L) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hh := (removalLabels_pointwise _).mp h i
  simp only [singleSet,Finset.mem_union,Finset.mem_sdiff] at *
  tauto

theorem exchangeMaskWeight_return {d:ℕ} (w:Fin d→ℝ) (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) (he:I.card=J.card) :
    exchangeMaskWeight w (K∪I) (L∪J) Finset.univ (singleSet I J)=
      unsignedMaskWeight w (K∪I) (L∪J) (singleSet I J)*
        (removalPairSign K I J*removalPairSign L I J) := by
  have hm : singleSet I J⊆singleSet (K∪I) (L∪J) := by
    rw [removalLabel_singleSet K L I J h]
    exact Finset.subset_union_left
  rw [exchangeMaskWeight_signed _ _ _ _ hm,removalLabel_switch_orientation K L I J h,
    removalLabel_singleSet K L I J h,shuffleSign_union_right _ _ _ (removalLabel_switch_disjoint K L I J h)]
  have hh := actual_exchange_return_sign K L I J h.1 h.2.1 h.2.2.1 h.2.2.2 he
  rw [← hh]
  unfold singleSet; ring

theorem removalLabel_signed_weight_eq {d:ℕ} (w:Fin d→ℝ) (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) (he:I.card=J.card) :
    (fockWeight (exchangeA w) K*fockWeight (exchangeA w) L*
      fockWeight (exchangeB w) I*fockWeight (exchangeB w) J)*
      (removalPairSign K I J*removalPairSign L I J) =
      exchangeMaskWeight w (K∪I) (L∪J) Finset.univ (singleSet I J)*
        doubleMaskWeight w (I∩J) ((K∪I)∩(L∪J)) := by
  rw [removalLabelWeight_eq w K L I J h,exchangeMaskWeight_return w K L I J h he]
  ring

end YangEvenCuts
