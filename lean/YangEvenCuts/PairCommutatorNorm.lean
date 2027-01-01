import YangEvenCuts.WeightedPairCommutator

/-! §4: dimension-independent operator norm of the pair commutator in
a canonical pair frame. All operators are concrete linear endomorphisms. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def planeDiagonal {n : ℕ} (j : Fin n) (S : Finset (Fin (2*n))) : ℂ :=
  1 - (if evenCoord j ∈ S then 1 else 0) - (if oddCoord j ∈ S then 1 else 0)

theorem planeDiagonal_norm_le {n : ℕ} (j : Fin n) (S : Finset (Fin (2*n))) :
    ‖planeDiagonal j S‖ ≤ 1 := by
  by_cases he : evenCoord j ∈ S <;> by_cases ho : oddCoord j ∈ S <;>
    simp [planeDiagonal,he,ho]

noncomputable def weightedDiagonal {n : ℕ} (b : Fin n → ℝ) (S : Finset (Fin (2*n))) : ℂ :=
  ∑ j, (b j : ℂ)^2 * planeDiagonal j S

theorem weighted_commutator_apply {n : ℕ} (b : Fin n → ℝ) (f : PlaneFock n)
    (S : Finset (Fin (2*n))) :
    (weightedLower b * star (weightedLower b) - star (weightedLower b) * weightedLower b) f S =
      weightedDiagonal b S * f S := by
  rw [weighted_commutator, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, pair_diagonal_apply]
  unfold weightedDiagonal planeDiagonal
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem weightedDiagonal_norm_le {n : ℕ} (b : Fin n → ℝ) (S : Finset (Fin (2*n))) :
    ‖weightedDiagonal b S‖ ≤ ∑ j, b j ^ 2 := by
  unfold weightedDiagonal
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (planeDiagonal_norm_le j S) (sq_nonneg (b j))

/-- Pointwise contraction of [A,A*] in the normalized pair frame. -/
theorem normalized_commutator_pointwise {n : ℕ} (b : Fin n → ℝ)
    (hb : ∑ j, b j^2 = 1) (f : PlaneFock n) (S : Finset (Fin (2*n))) :
    ‖(weightedLower b * star (weightedLower b) - star (weightedLower b) * weightedLower b) f S‖ ≤ ‖f S‖ := by
  rw [weighted_commutator_apply,norm_mul]
  have h := weightedDiagonal_norm_le b S
  rw [hb] at h
  simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (f S))

theorem normalized_commutator_contraction {n : ℕ} (b : Fin n → ℝ)
    (hb : ∑ j, b j^2 = 1) (f : PlaneFock n) :
    ‖(weightedLower b * star (weightedLower b) - star (weightedLower b) * weightedLower b) f‖ ≤ ‖f‖ := by
  have h :
      ‖(weightedLower b * star (weightedLower b) - star (weightedLower b) * weightedLower b) f‖^2 ≤ ‖f‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro S _
    exact pow_le_pow_left₀ (norm_nonneg _) (normalized_commutator_pointwise b hb f S) 2
  exact le_of_sq_le_sq h (norm_nonneg _)


#print axioms normalized_commutator_contraction
end YangEvenCuts
