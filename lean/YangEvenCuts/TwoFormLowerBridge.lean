import YangEvenCuts.FrameCAR
namespace YangEvenCuts
open scoped BigOperators
section
variable {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℂ R]
theorem algebra_pair_expansion (ann : ι → R) (x y : ι → ℂ)
    (ha : ∀ i j, ann i*ann j=-(ann j*ann i)) :
    (1/2 : ℂ) • ∑ i, ∑ j, (x i*y j - x j*y i) • (ann j*ann i) =
      (∑ j, y j • ann j) * (∑ i, x i • ann i) := by
  classical
  let f (i j : ι) := (x i*y j) • (ann j*ann i)
  have hf : (∑ i, ∑ j, f i j) = (∑ j, y j • ann j) * (∑ i, x i • ann i) := by
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
  have hs : (∑ i, ∑ j, (x j*y i) • (ann j*ann i)) = -∑ i,∑ j,f i j := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    unfold f
    rw [ha i j,smul_neg]
  simp only [sub_smul,Finset.sum_sub_distrib]
  change (1/2 : ℂ) • ((∑ i,∑ j,f i j) - _) = _
  rw [hs,hf,sub_neg_eq_add,← two_smul ℂ,smul_smul]
  norm_num
end

set_option maxHeartbeats 400000 in
theorem twoFormLower_wedge {n : ℕ} (e : Frame (2*n)) (a b : Fin (2*n)) :
    twoFormLower (wedge (e.vec a) (e.vec b)) = frameAnn e b * frameAnn e a := by
  let annF : Fin (2*n) → FockOp n := Reused.ann
  let x : Fin (2*n) → ℂ := fun i => star (e.vec a (singletonIndex i))
  let y : Fin (2*n) → ℂ := fun i => star (e.vec b (singletonIndex i))
  have ha (i j : Fin (2*n)) : annF i * annF j = -(annF j * annF i) := ann_anti i j
  have he := algebra_pair_expansion annF x y ha
  calc
    twoFormLower (wedge (e.vec a) (e.vec b)) =
        (1/2 : ℂ) • ∑ i, ∑ j, (x i*y j-x j*y i) • (annF j*annF i) := by
      unfold twoFormLower
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [skewOfForm_wedge_one_one,star_sub,star_mul,star_mul]
      change (y j*x i-y i*x j) • (annF j*annF i) = _
      rw [mul_comm (y j) (x i),mul_comm (y i) (x j)]
    _ = (∑ j, y j • annF j)*(∑ i, x i • annF i) := he
    _ = _ := rfl

set_option maxHeartbeats 600000 in
theorem twoFormLower_frame {n : ℕ} (w : Form (2*n) 2) (e : Frame (2*n)) (b : Fin n → ℝ)
    (h : ∀ I, w I = ∑ p, (b p : ℂ)*wedge (e.vec (evenCoord p)) (e.vec (oddCoord p)) I) :
    twoFormLower w = ∑ p, (b p : ℂ) • (frameAnn e (oddCoord p) * frameAnn e (evenCoord p)) := by
  have he : twoFormLower w =
      ∑ p, (b p : ℂ) • twoFormLower (wedge (e.vec (evenCoord p)) (e.vec (oddCoord p))) := by
    unfold twoFormLower
    rw [show w = fun I => ∑ p, (b p : ℂ)*wedge (e.vec (evenCoord p)) (e.vec (oddCoord p)) I from funext h,
      skewOfForm_sum]
    simp only [Matrix.sum_apply,skewOfForm_smul,Matrix.smul_apply,smul_eq_mul,star_sum,star_mul,
      Complex.star_def,Complex.conj_ofReal,Finset.sum_smul,Finset.smul_sum,smul_smul]
    let F (i j : Fin (2*n)) (p : Fin n) : FockOp n :=
      (1/2 * ((starRingEnd ℂ) (skewOfForm (wedge (e.vec (evenCoord p)) (e.vec (oddCoord p))) i j) * (b p : ℂ))) •
        (Reused.ann j * Reused.ann i)
    calc
      (∑ i, ∑ j, ∑ p, F i j p) = ∑ i, ∑ p, ∑ j, F i j p := by
        apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ j, F i j p := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        unfold F
        congr 1
        ring
  simp only [he,twoFormLower_wedge]


#print axioms twoFormLower_frame
end YangEvenCuts
