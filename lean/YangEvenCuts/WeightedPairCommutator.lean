import YangEvenCuts.ReusedHilbertFock
import YangEvenCuts.PairOperators
import YangEvenCuts.PairedEmbedding

/-! Exact disjoint-plane pair commutation and weighted canonical
commutator in the concrete finite-dimensional Hilbert Fock space. -/
namespace YangEvenCuts
open scoped BigOperators

abbrev PlaneFock (n : ℕ) := Reused.Fk (Fin (2*n))
abbrev FockOp (n : ℕ) := PlaneFock n →ₗ[ℂ] PlaneFock n

noncomputable def lowerPlane {n : ℕ} (j : Fin n) : FockOp n :=
  Reused.ann (oddCoord j) * Reused.ann (evenCoord j)

theorem lowerPlane_apply {n : ℕ} (j : Fin n) (f : PlaneFock n) (S : Finset (Fin (2*n))) :
    lowerPlane j f S = pairRemoval (evenCoord j) (oddCoord j) (fun T => f T) S := by
  unfold lowerPlane pairRemoval
  rw [mul_apply_eq_comp, reused_ann_eq_removal]
  congr 1

theorem lowerPlane_star_apply {n : ℕ} (j : Fin n) (f : PlaneFock n) (S : Finset (Fin (2*n))) :
    (star (lowerPlane j)) f S = pairCreation (evenCoord j) (oddCoord j) (fun T => f T) S := by
  unfold lowerPlane pairCreation
  rw [star_mul, Reused.star_ann, Reused.star_ann, mul_apply_eq_comp, reused_cre_eq_creation]
  congr 1
  funext T
  exact reused_cre_eq_creation _ f T

theorem pair_diagonal_apply {n : ℕ} (j : Fin n) (f : PlaneFock n) (S : Finset (Fin (2*n))) :
    (lowerPlane j * star (lowerPlane j) - star (lowerPlane j) * lowerPlane j) f S =
      (1 - (if evenCoord j ∈ S then (1 : ℂ) else 0) -
        (if oddCoord j ∈ S then (1 : ℂ) else 0)) * f S := by
  rw [LinearMap.sub_apply, PiLp.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    lowerPlane_apply, lowerPlane_star_apply]
  have h₁ : (fun T => (star (lowerPlane j)) f T) =
      pairCreation (evenCoord j) (oddCoord j) (fun T => f T) := by
    funext T
    exact lowerPlane_star_apply j f T
  have h₂ : (fun T => lowerPlane j f T) =
      pairRemoval (evenCoord j) (oddCoord j) (fun T => f T) := by
    funext T
    exact lowerPlane_apply j f T
  rw [h₁,h₂]
  exact pair_commutator_diagonal _ _ (even_ne_odd j j) _ S

/-- Two products of odd elements commute if all four cross pairs have
zero anticommutator. This elementary ring identity is exact. -/
theorem even_pair_commute {R : Type*} [Ring R] (a b c d : R)
    (hac : a*c = -(c*a)) (had : a*d = -(d*a))
    (hbc : b*c = -(c*b)) (hbd : b*d = -(d*b)) :
    (a*b)*(c*d) = (c*d)*(a*b) := by
  calc
    (a*b)*(c*d) = a*(b*c)*d := by simp only [mul_assoc]
    _ = -(a*c*b*d) := by rw [hbc]; simp [mul_assoc]
    _ = c*a*b*d := by rw [hac]; simp [mul_assoc]
    _ = c*a*(b*d) := by simp only [mul_assoc]
    _ = -(c*a*d*b) := by rw [hbd]; simp [mul_assoc]
    _ = -(c*(a*d)*b) := by simp only [mul_assoc]
    _ = (c*d)*(a*b) := by rw [had]; simp [mul_assoc]

theorem ann_star_distinct {n : ℕ} (i j : Fin (2*n)) (h : i ≠ j) :
    (Reused.ann i : FockOp n) * star (Reused.ann j) =
      -(star (Reused.ann j) * Reused.ann i) := by
  have e := (Reused.car_ann (ι := Fin (2*n))).car i j
  rw [if_neg h] at e
  calc
    (Reused.ann i : FockOp n) * star (Reused.ann j) =
      Reused.ann i * star (Reused.ann j) + (star (Reused.ann j) * Reused.ann i + -(star (Reused.ann j) * Reused.ann i)) := by simp
    _ = -(star (Reused.ann j) * Reused.ann i) := by rw [← add_assoc, e, zero_add]

/-- Distinct plane annihilation and creation commute as even words. -/
theorem crossPlane_commute {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    lowerPlane i * star (lowerPlane j) = star (lowerPlane j) * lowerPlane i := by
  unfold lowerPlane
  rw [star_mul]
  apply even_pair_commute
  · exact ann_star_distinct _ _ (even_ne_odd j i).symm
  · exact ann_star_distinct _ _ (fun e => h (oddCoord_injective n e))
  · exact ann_star_distinct _ _ (fun e => h (evenCoord_injective n e))
  · exact ann_star_distinct _ _ (even_ne_odd i j)

noncomputable def weightedLower {n : ℕ} (b : Fin n → ℝ) : FockOp n :=
  ∑ j, (b j : ℂ) • lowerPlane j

theorem weightedLower_star {n : ℕ} (b : Fin n → ℝ) :
    star (weightedLower b) = ∑ j, (b j : ℂ) • star (lowerPlane j) := by
  simp [weightedLower, star_sum, star_smul]

/-- All off-diagonal pair commutators vanish, so the weighted
commutator is the sum of b_j² times the single-plane commutators. -/
theorem weighted_commutator {n : ℕ} (b : Fin n → ℝ) :
    weightedLower b * star (weightedLower b) - star (weightedLower b) * weightedLower b =
      ∑ j, ((b j : ℂ)^2) •
        (lowerPlane j * star (lowerPlane j) - star (lowerPlane j) * lowerPlane j) := by
  classical
  rw [weightedLower_star, weightedLower]
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hswap :
      (∑ j : Fin n, ∑ i : Fin n, ((b i : ℂ) • lowerPlane i) * ((b j : ℂ) • star (lowerPlane j))) =
      ∑ i : Fin n, ∑ j : Fin n, ((b i : ℂ) • lowerPlane i) * ((b j : ℂ) • star (lowerPlane j)) :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub, pow_two]
  · intro j _ hji
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [crossPlane_commute i j (Ne.symm hji), mul_comm (b j : ℂ) (b i : ℂ), sub_self]
  · simp

#print axioms pair_diagonal_apply
#print axioms crossPlane_commute
#print axioms weighted_commutator
end YangEvenCuts
