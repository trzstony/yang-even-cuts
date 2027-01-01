import YangEvenCuts.InverseOverlapExpansion

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

noncomputable def inverseOverlapReturnTerm {d:ℕ} (x y:Reused.Fk (Fin d)) (q:FourSets (Fin d)) : ℂ :=
  (-1:ℂ)^((q.2.1\q.1)\q.2.2.1).card*
    shuffleSign (singleSet q.1 q.2.1\q.2.2.1) q.2.2.1*
    (-1:ℂ)^((q.1∩q.2.1)\q.2.2.2).card*
    x q.1*star (x (switchSet q.1 q.2.1 q.2.2.1))*
    star (y (switchSet q.2.1 q.1 q.2.2.1))*y q.2.1

theorem inverseOverlapFourTerm_eq_return {d:ℕ} (x y:Reused.Fk (Fin d)) (q:FourSets (Fin d))
    (h:removalLabelsOK q) :
    inverseOverlapFourTerm x y q=inverseOverlapReturnTerm x y (removalToReturn q) := by
  obtain ⟨K,L,I,J⟩:=q
  obtain ⟨h₁,h₂⟩:=removalToReturn_swapped K L I J h
  have ha : ((L∪J)\(K∪I))\singleSet I J=L\K := by
    ext i
    have hh:=(removalLabels_pointwise _).mp h i
    simp only [singleSet,Finset.mem_union,Finset.mem_sdiff] at *
    tauto
  have hb : ((K∪I)∩(L∪J))\(I∩J)=L∩K := by
    ext i
    have hh:=(removalLabels_pointwise _).mp h i
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at *
    tauto
  have hc : singleSet (K∪I) (L∪J)\singleSet I J=singleSet K L := by
    rw [removalLabel_singleSet K L I J h]
    ext i
    have hd : ¬(i∈singleSet I J ∧ i∈singleSet K L):=
      fun hh=>Finset.disjoint_left.mp (removalLabel_switch_disjoint K L I J h) hh.1 hh.2
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  unfold inverseOverlapFourTerm inverseOverlapReturnTerm removalToReturn
  simp only [Prod.fst,Prod.snd,ha,hb,hc,h₁,h₂,removalPairSigns_symmDiff]
  change (-1:ℂ)^L.card*shuffleSign (singleSet K L) (singleSet I J)*_*_*_*_=_
  rw [← Finset.card_sdiff_add_card_inter L K,pow_add]
  ring

theorem inverse_overlap_inner_reindexed {d:ℕ} (t:Fin d→ℝ) (ht:∀ i,0<t i)
    (x y:Reused.Fk (Fin d)) :
    ⟪inverseOverlapLeft t x,inverseOverlapRight t y⟫_ℂ=
      ∑ q:FourSets (Fin d),if returnLabelsOK q then inverseOverlapReturnTerm x y q else 0 := by
  rw [inverse_overlap_inner_four t ht x y,← Finset.sum_filter,← Finset.sum_filter,
    ← Finset.sum_subtype_eq_sum_filter,← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  exact Fintype.sum_equiv (exchangeLabelsEquiv (ι:=Fin d))
    (fun q=>inverseOverlapFourTerm x y q.val) (fun q=>inverseOverlapReturnTerm x y q.val)
    (fun q=>inverseOverlapFourTerm_eq_return x y q.val q.property)

end YangEvenCuts
