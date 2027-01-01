import YangEvenCuts.InversePhysicalExchangeSign
import YangEvenCuts.InverseMixedExpansion
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000

def InverseFixedParity {d:ℕ} (e:ℕ) (f:Reused.Fk (Fin d)):Prop:=
  ∀ S:Finset (Fin d),S.card%2≠e%2→f S=0

noncomputable def inverseMixedReturnTerm {d:ℕ} (w:Fin d→ℝ) (f g:Reused.Fk (Fin d)) (q:FourSets (Fin d)):ℂ:=
  (rotationGaugePhase q.1.card*rotationGaugePhase (switchSet q.1 q.2.1 q.2.2.1).card)*
    exchangeMaskWeight w q.1 q.2.1 Finset.univ q.2.2.1*
    doubleMaskWeight w q.2.2.2 (q.1∩q.2.1)*
    star (f q.1)*f (switchSet q.1 q.2.1 q.2.2.1)*
    g (switchSet q.2.1 q.1 q.2.2.1)*star (g q.2.1)

theorem inverse_mixed_removal_eq_return {d:ℕ} (w:Fin d→ℝ) (f g:Reused.Fk (Fin d)) (e:ℕ)
    (hf:InverseFixedParity e f) (q:FourSets (Fin d)) (h:removalLabelsOK q):
    inverseMixedRemovalTerm w f g q=inverseMixedReturnTerm w f g (removalToReturn q):=by
  obtain ⟨K,L,I,J⟩:=q
  obtain ⟨h₁,h₂⟩:=removalToReturn_swapped K L I J h
  unfold inverseMixedRemovalTerm inverseMixedReturnTerm removalToReturn
  simp only [Prod.fst,Prod.snd,h₁,h₂]
  by_cases he:Even (I.card+J.card)
  · rw [inverse_removalLabel_signed_weight_eq w K L I J h he]
  · have hc₁:(K∪I).card=K.card+I.card:=Finset.card_union_of_disjoint h.1
    have hc₂:(K∪J).card=K.card+J.card:=Finset.card_union_of_disjoint h.2.1
    unfold InverseFixedParity at hf
    by_cases hc:(K∪I).card%2=e%2
    · have hz:f (K∪J)=0:=hf _ (by rw [Nat.even_iff] at he; omega)
      simp [hz]
    · simp [hf _ hc]

theorem inverse_mixed_inner_reindexed {d:ℕ} (w:Fin d→ℝ) (f g:Reused.Fk (Fin d)) (e:ℕ)
    (hf:InverseFixedParity e f):
    ⟪complexContractionVec w f,complexContractionVec w g⟫_ℂ =
      ∑ q:FourSets (Fin d),if returnLabelsOK q then inverseMixedReturnTerm w f g q else 0:=by
  rw [inverse_mixed_inner_expanded,fourSet_sum_rotate]
  calc
    _=∑ q:FourSets (Fin d),if removalLabelsOK q then inverseMixedRemovalTerm w f g q else 0:=by
      simp [Fintype.sum_prod_type]
    _=_:=by
      rw [← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,← Finset.sum_subtype_eq_sum_filter]
      simp only [Finset.subtype_univ]
      exact Fintype.sum_equiv (exchangeLabelsEquiv (ι:=Fin d))
        (fun q=>inverseMixedRemovalTerm w f g q.val) (fun q=>inverseMixedReturnTerm w f g q.val)
        (fun q=>inverse_mixed_removal_eq_return w f g e hf q.val q.property)

noncomputable def inverseMixedReturnThree {d:ℕ} (w:Fin d→ℝ) (f g:Reused.Fk (Fin d)) (S T M:Finset (Fin d)):ℂ:=
  (rotationGaugePhase S.card*rotationGaugePhase (switchSet S T M).card)*
    exchangeMaskWeight w S T Finset.univ M*
    star (f S)*f (switchSet S T M)*g (switchSet T S M)*star (g T)

theorem inverse_mixed_double_sum {d:ℕ} (w:Fin d→ℝ) (f g:Reused.Fk (Fin d)) (S T M:Finset (Fin d)):
    (∑ D:Finset (Fin d),if returnLabelsOK (S,T,M,D) then inverseMixedReturnTerm w f g (S,T,M,D) else 0)=
      inverseMixedReturnThree w f g S T M:=by
  by_cases hm:M⊆singleSet S T
  · have he:(∑ D:Finset (Fin d),if returnLabelsOK (S,T,M,D) then inverseMixedReturnTerm w f g (S,T,M,D) else 0)=
        ∑ D∈(S∩T).powerset,inverseMixedReturnTerm w f g (S,T,M,D) := by
      rw [show (S∩T).powerset=Finset.univ.filter (fun D:Finset (Fin d)=>D⊆S∩T) by ext D; simp,Finset.sum_filter]
      simp only [returnLabelsOK,hm,true_and]
    rw [he]
    calc
      _ = inverseMixedReturnThree w f g S T M * ∑ D∈(S∩T).powerset,doubleMaskWeight w D (S∩T) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D hD
        unfold inverseMixedReturnTerm inverseMixedReturnThree
        simp only [Prod.fst,Prod.snd]
        ring
      _ = _ := by rw [doubleMaskWeight_sum,mul_one]
  · simp [returnLabelsOK,hm,inverseMixedReturnThree,exchangeMaskWeight_zero w S T M hm]

theorem inverse_tensorVec_apply {d:ℕ} (f g:Reused.Fk (Fin d)) (I J:Finset (Fin d)):
    tensorVec f g (I,J)=f I*g J:=rfl

theorem inverse_mixed_mask_sum {d:ℕ} (w:Fin d→ℝ) (f g:Reused.Fk (Fin d)) (S T:Finset (Fin d)):
    (∑ M:Finset (Fin d),inverseMixedReturnThree w f g S T M)=
      star (rotationGauge d (tensorVec f g) (S,T))*
      exchangeRotationWeighted w Finset.univ (rotationGauge d (tensorVec f g)) (S,T):=by
  rw [exchangeRotationWeighted_expand,show (Finset.univ:Finset (Fin d)).powerset=Finset.univ by ext M; simp,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  unfold inverseMixedReturnThree
  simp only [rotationGauge_apply,inverse_tensorVec_apply,star_mul,rotationGaugePhase_star]
  ring

theorem inverse_mixed_return_copy {d:ℕ} (w:Fin d→ℝ) (f g:Reused.Fk (Fin d)) (e:ℕ)
    (hf:InverseFixedParity e f):
    ⟪complexContractionVec w f,complexContractionVec w g⟫_ℂ =
      ⟪rotationGauge d (tensorVec f g),exchangeRotationWeighted w Finset.univ (rotationGauge d (tensorVec f g))⟫_ℂ:=by
  rw [inverse_mixed_inner_reindexed w f g e hf]
  simp only [Fintype.sum_prod_type,inverse_mixed_double_sum,inverse_mixed_mask_sum]
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  rw [RCLike.inner_apply]
  change _ = _ * star _
  ring

theorem inverse_gauge_block (d:ℕ) (f g:Reused.Fk (Fin d)):
    gaugeIdentify d (rotationGauge d (tensorVec f g))=blockTensor f g:=by
  ext U
  rw [←blockUnion_split U,gaugeIdentify_apply,rotationGauge_apply,inverse_tensorVec_apply,blockTensor_apply,←mul_assoc,rotationGaugePhase_sq,one_mul]

theorem inverse_mixed_return_physical {d:ℕ} (w:Fin d→ℝ) (f g:Reused.Fk (Fin d)) (e:ℕ)
    (hf:InverseFixedParity e f):
    ⟪complexContractionVec w f,complexContractionVec w g⟫_ℂ =
      ⟪blockTensor f g,physicalRotationWeighted w Finset.univ (blockTensor f g)⟫_ℂ:=by
  rw [inverse_mixed_return_copy w f g e hf,←inverse_gauge_block,←physicalRotationWeighted_conj]
  simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,gaugeIdentify_inner]

end YangEvenCuts
