import YangEvenCuts.BandPartition

/-! Block summation without dependence on the number of spectral bands.
A finite Schur estimate is equivalent to summing orthogonal band offsets,
and accommodates empty bands and independently bounded row/column sums. -/
namespace YangEvenCuts
open scoped BigOperators

theorem weighted_finite_cs {ι : Type*} (S : Finset ι) (w a : ι→ℝ)
    (hw : ∀ i∈S, 0≤w i) :
    (∑ i∈S,w i*a i)^2≤(∑ i∈S,w i)*(∑ i∈S,w i*(a i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i)*a i)
  have h1 : (∑ i∈S, Real.sqrt (w i)*(Real.sqrt (w i)*a i)) = ∑ i∈S,w i*a i := by
    apply Finset.sum_congr rfl; intro i hi
    rw [← mul_assoc,Real.mul_self_sqrt (hw i hi)]
  have h2 : (∑ i∈S, (Real.sqrt (w i))^2)=∑ i∈S,w i := by
    apply Finset.sum_congr rfl; intro i hi; exact Real.sq_sqrt (hw i hi)
  have h3 : (∑ i∈S, (Real.sqrt (w i)*a i)^2)=∑ i∈S,w i*(a i)^2 := by
    apply Finset.sum_congr rfl; intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
  simpa only [h1,h2,h3] using h

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem band_schur_bound (A X:EndOp E) (C:ℕ→ℕ→ℝ) (M:ℝ)
    (hM:0≤M) (hC:∀ k j,0≤C k j)
    (hrow:∀ k∈bandSupport A, ∑ j∈bandSupport A, C k j≤M)
    (hcol:∀ j∈bandSupport A, ∑ k∈bandSupport A, C k j≤M)
    (hblock:∀ k j, k∈bandSupport A → j∈bandSupport A →
      ∀ x:gramBand A j, ‖bandBlock A k j X x‖≤C k j*‖x‖)
    (x:E) : ‖X x‖≤M*‖x‖ := by
  let S := bandSupport A
  let a : ℕ→ℝ := fun j => ‖bandProj A j x‖
  have hsum (k : ℕ) (hk:k∈S) : ‖bandProj A k (X x)‖≤∑ j∈S,C k j*a j := by
    have he : bandProj A k (X x)=∑ j∈S,bandProj A k (X (bandProj A j x)) := by
      rw [← map_sum,← map_sum]
      rw [show (∑ j∈S,bandProj A j x)=x from band_partition A x]
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    let y : gramBand A j := ⟨bandProj A j x,bandProj_mem A j x⟩
    exact hblock k j hk hj y
  have hsq : ‖X x‖^2≤(M*‖x‖)^2 := by
    calc
      ‖X x‖^2=∑ k∈S,‖bandProj A k (X x)‖^2 := (band_partition_normSq A (X x)).symm
      _ ≤ ∑ k∈S,(∑ j∈S,C k j*a j)^2 := by
        apply Finset.sum_le_sum
        intro k hk
        exact pow_le_pow_left₀ (norm_nonneg _) (hsum k hk) 2
      _ ≤ ∑ k∈S,(∑ j∈S,C k j)*(∑ j∈S,C k j*(a j)^2) := by
        apply Finset.sum_le_sum
        intro k hk
        exact weighted_finite_cs S (C k) a (fun i _ => hC k i)
      _ ≤ ∑ k∈S,M*(∑ j∈S,C k j*(a j)^2) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_right (hrow k hk) (Finset.sum_nonneg fun j _ => mul_nonneg (hC k j) (sq_nonneg _))
      _ = M*(∑ j∈S,(∑ k∈S,C k j)*(a j)^2) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
      _ ≤ M*(∑ j∈S,M*(a j)^2) := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _))
      _ = _ := by
        rw [← Finset.mul_sum,show (∑ j∈S,(a j)^2)=‖x‖^2 from band_partition_normSq A x]
        ring
  exact le_of_sq_le_sq hsq (by positivity)

#print axioms band_schur_bound
end
end YangEvenCuts
