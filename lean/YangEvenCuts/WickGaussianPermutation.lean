import YangEvenCuts.WickGaussianScalar
import YangEvenCuts.WickFamilyPermutation

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem wickGaussian_product_monomial {s:ℕ} (f g:Fin s→ι) :
    (∏ i:ι,wickGaussianMonomial (wickMultiplicity f i) (wickMultiplicity g i))=
      (Fintype.card {e:Equiv.Perm (Fin s) // f∘e=g}:ℂ) := by
  classical
  rw [wickMatching_perm_card]
  simp_rw [wickGaussian_monomial]
  by_cases h:∀ i,wickMultiplicity f i=wickMultiplicity g i
  · rw [if_pos h,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (h i)]
  · rw [if_neg h,Nat.cast_zero]
    push_neg at h
    obtain ⟨i,hi⟩:=h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem wickGaussian_product_monomial_sum {s:ℕ} (f g:Fin s→ι) :
    (∏ i:ι,wickGaussianMonomial (wickMultiplicity f i) (wickMultiplicity g i))=
      ∑ e:Equiv.Perm (Fin s),if f∘e=g then (1:ℂ) else 0 := by
  classical
  rw [wickGaussian_product_monomial,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

theorem wickSample_weight_perm {s:ℕ} (g:ι→ℝ) (f:Fin s→ι) (e:Equiv.Perm (Fin s)) :
    (∏ k:Fin s,g ((f∘e) k))=∏ k:Fin s,g (f k) :=
  Fintype.prod_equiv e _ _ (fun k=>rfl)

theorem wickMomentTerm_perm {s:ℕ} (g:ι→ℝ) (f:Fin s→ι) (e:Equiv.Perm (Fin s)) :
    wickMomentTerm g (f∘e)=wickMomentTerm g f := by
  unfold wickMomentTerm
  rw [wickSample_weight_perm]
  simp_rw [wickMultiplicity_perm]

end
end YangEvenCuts
