import YangEvenCuts.ExchangeMaskWeights
import YangEvenCuts.TwoCopyWeightedExpansion

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def exchangeRootB (w:ι→ℝ) (i:ι) := Real.sqrt (exchangeB w i)

theorem exchangeRootB_sq (w:ι→ℝ) (i:ι) :
    exchangeRootB w i ^ 2 = exchangeB w i := by
  unfold exchangeRootB exchangeB
  exact Real.sq_sqrt (inv_nonneg.mpr (dilationG_pos _).le)

theorem fockWeight_rootB_sq (w:ι→ℝ) (S:Finset ι) :
    fockWeight (exchangeRootB w) S ^ 2 = fockWeight (exchangeB w) S := by
  unfold fockWeight
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Complex.ofReal_pow,exchangeRootB_sq]

noncomputable def exchangeContractionTerm (w:ι→ℝ) (f:Reused.Fk ι) (K I J:Finset ι) : ℂ :=
  if Disjoint K I ∧ Disjoint K J then
    fockWeight (exchangeA w) K*removalPairSign K I J*f (K∪I)*f (K∪J) else 0

noncomputable def exchangeContractionVec (w:ι→ℝ) (f:Reused.Fk ι) : CopyFock ι :=
  IsNilpotent.exp (copyContraction w)
    (tensorVec (fockD (exchangeRootB w) f) (fockD (exchangeRootB w) f))

theorem exchangeContractionVec_coeff (w:ι→ℝ) (f:Reused.Fk ι) (I J:Finset ι) :
    exchangeContractionVec w f (I,J)=
      fockWeight (exchangeRootB w) I*fockWeight (exchangeRootB w) J*
      ∑ K:Finset ι,exchangeContractionTerm w f K I J := by
  unfold exchangeContractionVec
  rw [copyContraction_weighted_exp_apply]
  have he : (fun i=>w i*(exchangeRootB w i)^2)=exchangeA w := by
    funext i
    rw [exchangeRootB_sq]
    rfl
  rw [he]
  rfl

theorem fockWeight_real (b:ι→ℝ) (S:Finset ι) :
    star (fockWeight b S)=fockWeight b S := by
  unfold fockWeight
  simp only [star_prod,Complex.star_def,Complex.conj_ofReal]

theorem removalPairSign_real (K I J:Finset ι) :
    star (removalPairSign K I J)=removalPairSign K I J := by
  unfold removalPairSign
  simp only [star_prod,star_mul,Complex.star_def,Reused.conj_sg,mul_comm]

theorem exchangeContractionTerm_real (w:ι→ℝ) (f:Reused.Fk ι)
    (hf:∀ S,star (f S)=f S) (K I J:Finset ι) :
    star (exchangeContractionTerm w f K I J)=exchangeContractionTerm w f K I J := by
  unfold exchangeContractionTerm
  split_ifs <;> simp [star_mul,fockWeight_real,removalPairSign_real,hf,mul_comm]

theorem exchangeContractionVec_real (w:ι→ℝ) (f:Reused.Fk ι)
    (hf:∀ S,star (f S)=f S) (I J:Finset ι) :
    star (exchangeContractionVec w f (I,J))=exchangeContractionVec w f (I,J) := by
  rw [exchangeContractionVec_coeff,star_mul,star_mul,star_sum]
  simp only [fockWeight_real,exchangeContractionTerm_real w f hf]
  ring

noncomputable def removalFourTerm (w:ι→ℝ) (f:Reused.Fk ι) (q:FourSets ι) : ℂ :=
  (fockWeight (exchangeA w) q.1*fockWeight (exchangeA w) q.2.1*
    fockWeight (exchangeB w) q.2.2.1*fockWeight (exchangeB w) q.2.2.2)*
    (removalPairSign q.1 q.2.2.1 q.2.2.2*removalPairSign q.2.1 q.2.2.1 q.2.2.2)*
    f (q.1∪q.2.2.1)*f (q.1∪q.2.2.2)*f (q.2.1∪q.2.2.1)*f (q.2.1∪q.2.2.2)

theorem exchangeContractionVec_norm_expanded (w:ι→ℝ) (f:Reused.Fk ι)
    (hf:∀ S,star (f S)=f S) :
    ((‖exchangeContractionVec w f‖^2:ℝ):ℂ)=
      ∑ I:Finset ι,∑ J:Finset ι,∑ K:Finset ι,∑ L:Finset ι,
        if removalLabelsOK (K,L,I,J) then removalFourTerm w f (K,L,I,J) else 0 := by
  rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def,
    exchangeContractionVec_real w f hf,exchangeContractionVec_coeff]
  rw [← sq, mul_pow,mul_pow,fockWeight_rootB_sq,fockWeight_rootB_sq,sq]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  apply Finset.sum_congr rfl
  intro L hL
  unfold exchangeContractionTerm removalFourTerm removalLabelsOK
  by_cases h₁:Disjoint K I ∧ Disjoint K J <;> by_cases h₂:Disjoint L I ∧ Disjoint L J
  · simp [h₁,h₂,h₁.1,h₁.2,h₂.1,h₂.2]; ring
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₂ ⟨h.2.2.1,h.2.2.2⟩]
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₁ ⟨h.1,h.2.1⟩]
  · simp [h₁,h₂,show ¬(Disjoint K I ∧ Disjoint K J ∧ Disjoint L I ∧ Disjoint L J) from fun h=>h₁ ⟨h.1,h.2.1⟩]

end
end YangEvenCuts
