import YangEvenCuts.ComplexRotationReturn
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 450000
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def inverseMixedRemovalTerm (w:ι→ℝ) (f g:Reused.Fk ι) (q:FourSets ι):ℂ:=
  (fockWeight (exchangeA w) q.1*fockWeight (exchangeA w) q.2.1*
    fockWeight (exchangeB w) q.2.2.1*fockWeight (exchangeB w) q.2.2.2)*
    (removalPairSign q.1 q.2.2.1 q.2.2.2*removalPairSign q.2.1 q.2.2.1 q.2.2.2)*
    star (f (q.1∪q.2.2.1))*f (q.1∪q.2.2.2)*g (q.2.1∪q.2.2.1)*star (g (q.2.1∪q.2.2.2))

theorem inverse_mixed_inner_expanded (w:ι→ℝ) (f g:Reused.Fk ι):
    ⟪complexContractionVec w f,complexContractionVec w g⟫_ℂ =
      ∑ I:Finset ι,∑ J:Finset ι,∑ K:Finset ι,∑ L:Finset ι,
        if removalLabelsOK (K,L,I,J) then inverseMixedRemovalTerm w f g (K,L,I,J) else 0:=by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  rw [RCLike.inner_apply,mul_comm]
  change star (complexContractionVec w f (I,J))*complexContractionVec w g (I,J)=_
  rw [complexContractionVec_coeff,complexContractionVec_coeff]
  simp only [star_mul,star_sum,fockWeight_real]
  have hweight : fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J *
      (fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J) =
      fockWeight (exchangeB w) I * fockWeight (exchangeB w) J := by
    rw [← fockWeight_rootB_sq,← fockWeight_rootB_sq]
    ring
  rw [show (∑ K, star (complexContractionTerm w f K I J)) *
      (fockWeight (exchangeRootB w) J * fockWeight (exchangeRootB w) I) *
      (fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J *
      ∑ K, complexContractionTerm w g K I J) =
      (fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J *
      (fockWeight (exchangeRootB w) I * fockWeight (exchangeRootB w) J)) *
      ((∑ K, star (complexContractionTerm w f K I J)) *
      ∑ K, complexContractionTerm w g K I J) by ring, hweight]
  rw [Finset.sum_mul,Finset.mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  apply Finset.sum_congr rfl
  intro L hL
  unfold complexContractionTerm inverseMixedRemovalTerm removalLabelsOK
  by_cases h₁:Disjoint K I ∧ Disjoint K J <;> by_cases h₂:Disjoint L I ∧ Disjoint L J
  · simp [h₁,h₂,h₁.1,h₁.2,h₂.1,h₂.2,star_mul,fockWeight_real,removalPairSign_real]; ring
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₂ ⟨h.2.2.1,h.2.2.2⟩]
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₁ ⟨h.1,h.2.1⟩]
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₁ ⟨h.1,h.2.1⟩]
end
end YangEvenCuts
