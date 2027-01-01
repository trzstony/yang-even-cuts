import YangEvenCuts.GramSquareRoot
import Mathlib.Algebra.Order.Floor.Semiring

/-! Actual finite partition of a finite-dimensional Hilbert space into
integer spectral bands of D. Empty bands need not be included. -/
namespace YangEvenCuts
open scoped BigOperators
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def bandIndex (A:EndOp E) (i:Fin (Module.finrank ℂ E)) : ℕ :=
  ⌊Real.sqrt (gramEigenvalues A i+1)⌋₊

theorem bandIndex_iff (A:EndOp E) (i:Fin (Module.finrank ℂ E)) (j:ℕ) :
    bandIndex A i=j ↔ (j:ℝ)^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<((j:ℝ)+1)^2 := by
  let u := Real.sqrt (gramEigenvalues A i+1)
  have hu : 0≤u := Real.sqrt_nonneg _
  have hu2 : u^2=gramEigenvalues A i+1 :=
    Real.sq_sqrt (by linarith [gramEigenvalues_nonneg A i])
  have hj : 0≤(j:ℝ) := by positivity
  have h1 : (j:ℝ)≤u ↔ (j:ℝ)^2≤gramEigenvalues A i+1 := by
    rw [← hu2]
    constructor
    · intro h; exact pow_le_pow_left₀ hj h 2
    · intro h; exact le_of_sq_le_sq h hu
  have h2 : u<(j:ℝ)+1 ↔ gramEigenvalues A i+1<((j:ℝ)+1)^2 := by
    rw [← hu2]
    constructor
    · intro h; exact pow_lt_pow_left₀ h hu (by decide)
    · intro h; by_contra hn; have he := pow_le_pow_left₀ (by positivity : 0≤(j:ℝ)+1) (le_of_not_gt hn) 2; linarith
  unfold bandIndex
  change ⌊u⌋₊=j ↔ _
  rw [← h1,← h2,← Nat.le_floor_iff hu]
  have ht : u<(j:ℝ)+1 ↔ ⌊u⌋₊<j+1 := by
    rw [Nat.floor_lt hu,Nat.cast_succ]
  rw [ht]
  omega

theorem bandIndex_pos (A:EndOp E) (i:Fin (Module.finrank ℂ E)) : 1≤bandIndex A i := by
  unfold bandIndex
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
  norm_cast
  have h := Real.sqrt_le_sqrt (show (1:ℝ)≤gramEigenvalues A i+1 by linarith [gramEigenvalues_nonneg A i])
  simpa using h

noncomputable def bandSupport (A:EndOp E) : Finset ℕ :=
  Finset.univ.image (bandIndex A)

theorem bandSupport_pos (A:EndOp E) (j:ℕ) (hj:j∈bandSupport A) : 1≤j := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  exact bandIndex_pos A i

theorem bandProj_repr_nat (A:EndOp E) (j:ℕ) (x:E) (i:Fin (Module.finrank ℂ E)) :
    (gramBasis A).repr (bandProj A j x) i=if bandIndex A i=j then (gramBasis A).repr x i else 0 := by
  classical
  rw [bandProj_repr]
  simp only [← bandIndex_iff]

theorem band_partition (A:EndOp E) (x:E) :
    ∑ j∈bandSupport A, bandProj A j x=x := by
  classical
  apply (gramBasis A).repr.injective
  ext i
  rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [bandProj_repr_nat]
  rw [Finset.sum_eq_single (bandIndex A i)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact False.elim (h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem band_partition_normSq (A:EndOp E) (x:E) :
    ∑ j∈bandSupport A, ‖bandProj A j x‖^2=‖x‖^2 := by
  classical
  have h (j:ℕ) : ‖bandProj A j x‖^2=
      ∑ i, if bandIndex A i=j then ‖(gramBasis A).repr x i‖^2 else 0 := by
    rw [← (gramBasis A).repr.norm_map (bandProj A j x),EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl; intro i _
    rw [bandProj_repr_nat]
    split_ifs <;> simp
  simp only [h]
  rw [Finset.sum_comm,← (gramBasis A).repr.norm_map x,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single (bandIndex A i)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact False.elim (h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

#print axioms band_partition
#print axioms band_partition_normSq
end
end YangEvenCuts
