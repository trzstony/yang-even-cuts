import YangEvenCuts.ExchangeContractionSquare
import YangEvenCuts.ExchangeMaskSign

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def returnFourTerm (w:ι→ℝ) (f:Reused.Fk ι) (q:FourSets ι) : ℂ :=
  exchangeMaskWeight w q.1 q.2.1 Finset.univ q.2.2.1*
    doubleMaskWeight w q.2.2.2 (q.1∩q.2.1)*
    f q.1*f (switchSet q.1 q.2.1 q.2.2.1)*
    f (switchSet q.2.1 q.1 q.2.2.1)*f q.2.1

theorem removalFourTerm_eq_return {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hf:∀ S,S.card≠p→f S=0) (q:FourSets (Fin d)) (h:removalLabelsOK q) :
    removalFourTerm w f q=returnFourTerm w f (removalToReturn q) := by
  obtain ⟨K,L,I,J⟩:=q
  obtain ⟨h₁,h₂⟩:=removalToReturn_swapped K L I J h
  unfold removalFourTerm returnFourTerm removalToReturn
  simp only [Prod.fst,Prod.snd,h₁,h₂]
  by_cases he:I.card=J.card
  · rw [removalLabel_signed_weight_eq w K L I J h he]
  · have hc₁ : (K∪I).card=K.card+I.card:=Finset.card_union_of_disjoint h.1
    have hc₂ : (K∪J).card=K.card+J.card:=Finset.card_union_of_disjoint h.2.1
    by_cases hc:(K∪I).card=p
    · have hzero := hf (K∪J) (by omega)
      simp [hzero]
    · simp [hf _ hc]

theorem fourSet_sum_rotate {α β:Type*} [Fintype α] [AddCommMonoid β] (f:α→α→α→α→β) :
    (∑ I:α,∑ J:α,∑ K:α,∑ L:α,f K L I J) = ∑ K:α,∑ L:α,∑ I:α,∑ J:α,f K L I J := by
  calc
    _ = ∑ IJ:α×α,∑ KL:α×α,f KL.1 KL.2 IJ.1 IJ.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ KL:α×α,∑ IJ:α×α,f KL.1 KL.2 IJ.1 IJ.2 := Finset.sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]

theorem sum_removal_to_return {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hf:∀ S,S.card≠p→f S=0) :
    (∑ q:FourSets (Fin d),if removalLabelsOK q then removalFourTerm w f q else 0)=
      ∑ q:FourSets (Fin d),if returnLabelsOK q then returnFourTerm w f q else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  exact Fintype.sum_equiv (exchangeLabelsEquiv (ι:=Fin d))
    (fun q=>removalFourTerm w f q.val) (fun q=>returnFourTerm w f q.val)
    (fun q=>removalFourTerm_eq_return w f p hf q.val q.property)

theorem exchangeContractionVec_norm_reindexed {d:ℕ} (w:Fin d→ℝ) (f:Reused.Fk (Fin d)) (p:ℕ)
    (hf:∀ S,star (f S)=f S) (hg:∀ S,S.card≠p→f S=0) :
    ((‖exchangeContractionVec w f‖^2:ℝ):ℂ)=
      ∑ q:FourSets (Fin d),if returnLabelsOK q then returnFourTerm w f q else 0 := by
  rw [exchangeContractionVec_norm_expanded w f hf,fourSet_sum_rotate]
  calc
    _ = ∑ q:FourSets (Fin d),if removalLabelsOK q then removalFourTerm w f q else 0 := by
      simp [Fintype.sum_prod_type]
    _ = _ := sum_removal_to_return w f p hg

end
end YangEvenCuts
