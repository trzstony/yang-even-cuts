import YangEvenCuts.Foundations

/-! The coefficient count in §1: actual ordered partitions of the plane
indices, and the exact factorial normalizing identity. The bridge from
these plane subsets to the full exterior multiplication is proved separately. -/
namespace YangEvenCuts

open scoped BigOperators

/-- Count of ordered plane partitions into half-degrees r,s,t. For each
first subset I, choose the second subset of size s in its complement.
The third subset is then uniquely determined. -/
noncomputable def partitionCount (r s t : ℕ) : ℕ :=
  ∑ I : DetIndex (r+s+t) r,
    (((Finset.univ : Finset (Fin (r+s+t))) \ I.val).powersetCard s).card

theorem partitionCount_eq (r s t : ℕ) :
    partitionCount r s t = (r+s+t).choose r * (s+t).choose s := by
  classical
  unfold partitionCount
  have h (I : DetIndex (r+s+t) r) :
      (((Finset.univ : Finset (Fin (r+s+t))) \ I.val).powersetCard s).card =
        (s+t).choose s := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin, I.property]
    congr 1
    omega
  simp only [h, Finset.sum_const, Finset.card_univ, detIndex_card, nsmul_eq_mul, Nat.cast_id]

theorem choose_real_factorial {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) /
      ((k.factorial : ℝ)*((n-k).factorial : ℝ)) := by
  have hden : (k.factorial : ℝ)*((n-k).factorial : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hden).2
  have h := Nat.choose_mul_factorial_mul_factorial hk
  exact_mod_cast (show n.choose k * (k.factorial * (n-k).factorial) = n.factorial by
    simpa only [Nat.mul_assoc] using h)

theorem choose_three_factorial (r s t : ℕ) :
    ((r+s+t).choose r : ℝ) =
      ((r+s+t).factorial : ℝ) /
        ((r.factorial : ℝ)*((s+t).factorial : ℝ)) := by
  rw [choose_real_factorial (by omega : r ≤ r+s+t)]
  rw [show r+s+t-r=s+t by omega]

theorem partitionCount_factorial (r s t : ℕ) :
    (partitionCount r s t : ℝ) =
      ((r+s+t).factorial : ℝ) /
        ((r.factorial : ℝ)*(s.factorial : ℝ)*(t.factorial : ℝ)) := by
  rw [partitionCount_eq, Nat.cast_mul, choose_three_factorial,
    choose_real_factorial (by omega : s ≤ s+t)]
  rw [show s+t-s=t by omega]
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  have hs : (s.factorial : ℝ) ≠ 0 := by positivity
  have ht : (t.factorial : ℝ) ≠ 0 := by positivity
  have hst : ((s+t).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- Squared normalized count of the ordered partitions is exactly the
paper's Yang constant, without an asymptotic or a numerical assumption. -/
theorem flat_count_constant (r s t : ℕ) :
    (partitionCount r s t : ℝ)^2 /
      (((r+s+t).choose r : ℝ)*((r+s+t).choose s : ℝ)*((r+s+t).choose t : ℝ))
      = yang r s t := by
  rw [partitionCount_factorial, choose_three_factorial,
    choose_real_factorial (by omega : s ≤ r+s+t),
    choose_real_factorial (by omega : t ≤ r+s+t)]
  rw [show r+s+t-s=t+r by omega, show r+s+t-t=r+s by omega]
  unfold yang
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  have hs : (s.factorial : ℝ) ≠ 0 := by positivity
  have ht : (t.factorial : ℝ) ≠ 0 := by positivity
  have hn : ((r+s+t).factorial : ℝ) ≠ 0 := by positivity
  have hrs : ((r+s).factorial : ℝ) ≠ 0 := by positivity
  have hst : ((s+t).factorial : ℝ) ≠ 0 := by positivity
  have htr : ((t+r).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- The exact numerical conversion in Corollary 1.2. The half-particle
number is h, the number of planes m, and the half-cut k. -/
theorem b26_factorial_conversion (m h k : ℕ) (hk : k ≤ h) (hh : h ≤ m) :
    yang k (h-k) (m-h) =
      (h.choose k : ℝ) * ((m-h+k).choose k : ℝ) / (m.choose k : ℝ) := by
  rw [choose_real_factorial hk, choose_real_factorial (by omega : k ≤ m-h+k),
    choose_real_factorial (by omega : k ≤ m)]
  rw [show m-h+k-k=m-h by omega]
  unfold yang
  rw [show k+(h-k)=h by omega, show h-k+(m-h)=m-k by omega,
    show h+(m-h)=m by omega]
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hmh : ((m-h).factorial : ℝ) ≠ 0 := by positivity
  have hhk : ((h-k).factorial : ℝ) ≠ 0 := by positivity
  have hmk : ((m-k).factorial : ℝ) ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

#print axioms partitionCount_eq
#print axioms choose_real_factorial
#print axioms choose_three_factorial
#print axioms partitionCount_factorial
#print axioms flat_count_constant
#print axioms b26_factorial_conversion
end YangEvenCuts
