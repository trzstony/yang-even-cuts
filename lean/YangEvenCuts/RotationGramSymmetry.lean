import YangEvenCuts.RotationGramCoeff

namespace YangEvenCuts
open scoped BigOperators

/-- The two Gram matrices of a complex rectangular split matrix have
identical squared Hilbert--Schmidt norms, without a rank assumption. -/
theorem rectangular_gram_purity {ι κ:Type*} [Fintype ι] [Fintype κ] (M:ι→κ→ℂ) :
    (∑ i:ι,∑ j:ι,‖∑ k:κ,M i k*star (M j k)‖^2)=
      ∑ k:κ,∑ l:κ,‖∑ i:ι,M i k*star (M i l)‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul',← Complex.star_def,
    star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ IJ:ι×ι,∑ KL:κ×κ,
      (M IJ.2 KL.2*star (M IJ.1 KL.2))*(M IJ.1 KL.1*star (M IJ.2 KL.1)) := by
        simp [Fintype.sum_prod_type]
    _ = ∑ KL:κ×κ,∑ IJ:ι×ι,
      (M IJ.2 KL.2*star (M IJ.1 KL.2))*(M IJ.1 KL.1*star (M IJ.2 KL.1)) := Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem remainingPurity_eq_left {d h a:ℕ} (f:Form d (h+a)) :
    remainingPurity f=∑ K:DetIndex d h,∑ L:DetIndex d h,‖pureCutRDM f K L‖^2 := by
  exact (rectangular_gram_purity (cutCoeff f)).symm

end YangEvenCuts
