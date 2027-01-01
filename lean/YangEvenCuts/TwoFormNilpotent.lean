import YangEvenCuts.TwoFormLowerBridge

/-! Explicit nilpotence cutoff for the physical two-form annihilator:
each pair removal raises the queried occupation cardinality by two.
Its actual adjoint has the same cutoff. -/
namespace YangEvenCuts
open scoped BigOperators

theorem pair_ann_high_zero {d q : ℕ} (i j : Fin d) (f : Reused.Fk (Fin d))
    (hf : ∀ S : Finset (Fin d), q<S.card → f S=0)
    (S : Finset (Fin d)) (hS : q<S.card+2) :
    (Reused.ann j (Reused.ann i f)) S=0 := by
  rw [Reused.ann_apply]
  by_cases hj:j∈S
  · simp [hj]
  · rw [if_neg hj,Reused.ann_apply]
    by_cases hi:i∈insert j S
    · simp [hi]
    · rw [if_neg hi,hf]
      · simp
      · rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hj]
        omega

theorem twoFormLower_high_zero {n q : ℕ} (w : Form (2*n) 2) (f:PlaneFock n)
    (hf : ∀ S : Finset (Fin (2*n)), q<S.card → f S=0)
    (S : Finset (Fin (2*n))) (hS:q<S.card+2) :
    twoFormLower w f S=0 := by
  unfold twoFormLower
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply,mul_apply_eq_comp]
  have h : (∑ i : Fin (2*n), ∑ j : Fin (2*n), star (skewOfForm w i j) * (Reused.ann j (Reused.ann i f)) S)=0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [pair_ann_high_zero i j f hf S hS,mul_zero]
  rw [h,mul_zero]

/-- Every power whose degree exceeds the whole orbital count vanishes. -/
theorem twoFormLower_power_support {n : ℕ} (w : Form (2*n) 2) (f:PlaneFock n)
    (h : ℕ) (S : Finset (Fin (2*n))) (hS : 2*n<S.card+2*h) :
    ((twoFormLower w)^h) f S=0 := by
  induction h generalizing S with
  | zero =>
    have hcard : S.card≤2*n := by simpa using Finset.card_le_univ S
    simp at hS
    omega
  | succ h ih =>
    rw [pow_succ',mul_apply_eq_comp]
    by_cases hh : 2*h≤2*n
    · apply twoFormLower_high_zero (q:=2*n-2*h)
      · intro T hT
        exact ih T (by omega)
      · omega
    · have hz : ((twoFormLower w)^h) f = 0 := by
        ext T
        exact ih T (by omega)
      rw [hz,LinearMap.map_zero,PiLp.zero_apply]

theorem twoFormLower_nilpotent {n : ℕ} (w : Form (2*n) 2) :
    (twoFormLower w)^(n+1)=0 := by
  ext f S
  rw [LinearMap.zero_apply,PiLp.zero_apply]
  exact twoFormLower_power_support w f (n+1) S (by omega)

theorem twoFormUpper_nilpotent {n : ℕ} (w : Form (2*n) 2) :
    (star (twoFormLower w))^(n+1)=0 := by
  simpa only [star_pow,star_zero] using congrArg star (twoFormLower_nilpotent w)

#print axioms twoFormLower_nilpotent
end YangEvenCuts
