import YangEvenCuts.TwoCopyRemovalCoordinates
import YangEvenCuts.GradeFock

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

theorem copyContraction_exp_apply (w:ι→ℝ) (x:CopyFock ι) (S T:Finset ι) :
    IsNilpotent.exp (copyContraction w) x (S,T)=
      ∑ K:Finset ι, if Disjoint K S ∧ Disjoint K T then
        fockWeight w K*removalPairSign K S T*x (K∪S,K∪T) else 0 := by
  rw [copyContraction_exp_powerset]
  simp only [LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,copyRemovalProduct_apply]
  have he : (Finset.univ : Finset ι).powerset = Finset.univ := by ext K; simp
  rw [he]

theorem weightedRemovalTerm (w b:ι→ℝ) (f g:Reused.Fk ι) (K S T:Finset ι)
    (hs:Disjoint K S) (ht:Disjoint K T) :
    fockWeight w K*removalPairSign K S T*(tensorVec (fockD b f) (fockD b g)) (K∪S,K∪T)=
      fockWeight b S*fockWeight b T*fockWeight (fun i=>w i*b i^2) K*
        removalPairSign K S T*f (K∪S)*g (K∪T) := by
  change _ * _ * (fockD b f (K∪S)*fockD b g (K∪T))=_
  simp only [fockD_apply,fockWeight_mul]
  have e₁ : fockWeight b (K∪S)=fockWeight b K*fockWeight b S :=
    Finset.prod_union hs
  have e₂ : fockWeight b (K∪T)=fockWeight b K*fockWeight b T :=
    Finset.prod_union ht
  have e₃ : fockWeight (fun i=>b i^2) K=(fockWeight b K)^2 := by
    simp only [fockWeight,Complex.ofReal_pow,Finset.prod_pow]
  rw [e₁,e₂,e₃]
  ring

/-- Exact weighted contraction coefficients, with arbitrary inputs.
Repeated indices contribute zero by disjointness. -/
theorem copyContraction_weighted_exp_apply (w b:ι→ℝ) (f g:Reused.Fk ι) (S T:Finset ι) :
    IsNilpotent.exp (copyContraction w) (tensorVec (fockD b f) (fockD b g)) (S,T)=
      fockWeight b S*fockWeight b T * ∑ K:Finset ι,
        if Disjoint K S ∧ Disjoint K T then
          fockWeight (fun i=>w i*b i^2) K*removalPairSign K S T*f (K∪S)*g (K∪T)
        else 0 := by
  rw [copyContraction_exp_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  split_ifs with h
  · rw [weightedRemovalTerm w b f g K S T h.1 h.2]
    ring
  · ring

/-- The exponential on equally homogeneous inputs has only equal
bidegrees, as asserted in the manuscript. -/
theorem copyContraction_weighted_bidegree (w b:ι→ℝ) (f g:Reused.Fk ι) (p:ℕ)
    (hf:∀ S,S.card≠p→f S=0) (hg:∀ S,S.card≠p→g S=0)
    (S T:Finset ι) (hne:S.card≠T.card) :
    IsNilpotent.exp (copyContraction w) (tensorVec (fockD b f) (fockD b g)) (S,T)=0 := by
  rw [copyContraction_weighted_exp_apply]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro K hK
  split_ifs with h
  · have hS := Finset.card_union_of_disjoint h.1
    have hT := Finset.card_union_of_disjoint h.2
    by_cases he:(K∪S).card=p
    · rw [hg _ (by omega),mul_zero]
    · simp [hf _ he]
  · rfl

theorem copyContraction_weighted_grade_apply (w b:ι→ℝ) (f g:Reused.Fk ι) (p:ℕ)
    (hf:∀ S,S.card≠p→f S=0) (S T:Finset ι) :
    IsNilpotent.exp (copyContraction w) (tensorVec (fockD b f) (fockD b g)) (S,T)=
      fockWeight b S*fockWeight b T * ∑ K:Finset ι,
        if Disjoint K S ∧ Disjoint K T ∧ K.card+S.card=p then
          fockWeight (fun i=>w i*b i^2) K*removalPairSign K S T*f (K∪S)*g (K∪T)
        else 0 := by
  rw [copyContraction_weighted_exp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro K hK
  by_cases h : Disjoint K S ∧ Disjoint K T
  · rw [if_pos h]
    by_cases he : K.card+S.card=p
    · rw [if_pos ⟨h.1,h.2,he⟩]
    · rw [if_neg (fun hh=>he hh.2.2)]
      have hS := Finset.card_union_of_disjoint h.1
      have hz : (K∪S).card≠p := by omega
      simp [hf _ hz]
  · rw [if_neg h,if_neg (fun hh=>h ⟨hh.1,hh.2.1⟩)]

end
end YangEvenCuts
