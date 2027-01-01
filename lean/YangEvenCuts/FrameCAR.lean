import YangEvenCuts.FrameWeights
import YangEvenCuts.PairIterateBound

/-! Actual rotated fermionic annihilators and the transformation of the
two-form contraction under the verified unitary paired normal form. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def frameAnn {n : ℕ} (e : Frame (2*n)) (a : Fin (2*n)) : FockOp n :=
  ∑ i, star (e.vec a (singletonIndex i)) • Reused.ann i

theorem frameAnn_star {n : ℕ} (e : Frame (2*n)) (a : Fin (2*n)) :
    star (frameAnn e a) = ∑ i, (e.vec a (singletonIndex i)) • star (Reused.ann i) := by
  simp [frameAnn,star_sum,star_smul,star_star]

theorem frameAnn_CAR {n : ℕ} (e : Frame (2*n)) :
    Reused.CAR (frameAnn e) := by
  classical
  constructor
  · intro a b
    unfold frameAnn
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm (f := fun i j =>
      (star (e.vec b (singletonIndex i)) * star (e.vec a (singletonIndex j))) •
        (Reused.ann j * Reused.ann i))]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [mul_comm (star (e.vec b (singletonIndex j))) (star (e.vec a (singletonIndex i))),
      ← smul_add, (Reused.car_ann (ι := Fin (2*n))).anti,smul_zero]
  · intro a b
    rw [frameAnn_star]
    unfold frameAnn
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm (f := fun i j =>
      ((e.vec b (singletonIndex i)) * star (e.vec a (singletonIndex j))) •
        (Reused.ann j * star (Reused.ann i)))]
    rw [← Finset.sum_add_distrib]
    have he (i : Fin (2*n)) :
        (∑ j, (e.vec b (singletonIndex j) * star (e.vec a (singletonIndex i))) •
          (Reused.ann i * star (Reused.ann j)) +
          ∑ j, (star (e.vec a (singletonIndex i)) * e.vec b (singletonIndex j)) •
          (star (Reused.ann j) * Reused.ann i)) =
          ((star (e.vec a (singletonIndex i)) * e.vec b (singletonIndex i))) • (1:FockOp n) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [mul_comm (e.vec b _) (star (e.vec a _)),← smul_add,
        (Reused.car_ann (ι := Fin (2*n))).car]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h; simp [Ne.symm h]
      · simp
    simp only [he,← Finset.sum_smul,frameCoord_inner]
    split_ifs <;> simp

noncomputable def twoFormLower {n : ℕ} (w : Form (2*n) 2) : FockOp n :=
  (1/2 : ℂ) • ∑ i, ∑ j, star (skewOfForm w i j) • (Reused.ann j * Reused.ann i)

#print axioms frameAnn_CAR
end YangEvenCuts
