import YangEvenCuts.BandWordAnalytic
import YangEvenCuts.SpectralSeparation

/-! Actual spectral bands of D=(A†A+1)^(1/2), constructed from the
finite Gram spectral theorem. Their invariant norm bound is justified
in the orthonormal spectral coordinates. -/
namespace YangEvenCuts
open scoped BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def gramBasis (A : EndOp E) :=
  (LinearMap.isSymmetric_adjoint_mul_self A).eigenvectorBasis
    (rfl : Module.finrank ℂ E = Module.finrank ℂ E)

noncomputable def gramEigenvalues (A : EndOp E) : Fin (Module.finrank ℂ E) → ℝ :=
  (LinearMap.isSymmetric_adjoint_mul_self A).eigenvalues rfl

theorem gramBasis_diag (A : EndOp E) (x:E) (i:Fin (Module.finrank ℂ E)) :
    (gramBasis A).repr ((alN A+1) x) i =
      ((gramEigenvalues A i + 1 : ℝ):ℂ) * (gramBasis A).repr x i := by
  have h := (LinearMap.isSymmetric_adjoint_mul_self A).eigenvectorBasis_apply_self_apply rfl x i
  rw [LinearMap.add_apply,map_add,PiLp.add_apply,one_apply_eq_self]
  change (gramBasis A).repr (alN A x) i + (gramBasis A).repr x i = _
  have he : (gramBasis A).repr (alN A x) i = (gramEigenvalues A i : ℂ)*(gramBasis A).repr x i := by
    exact h
  rw [he]
  push_cast
  ring

noncomputable def gramBand (A : EndOp E) (j : ℝ) : Submodule ℂ E where
  carrier := {x | ∀ i, ¬(j^2 ≤ gramEigenvalues A i+1 ∧ gramEigenvalues A i+1 < (j+1)^2) →
      (gramBasis A).repr x i=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    simp [map_add,PiLp.add_apply,hx i hi,hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [map_smul,PiLp.smul_apply,hx i hi]

theorem gramBand_invariant (A : EndOp E) (j : ℝ) (x:E) (hx : x∈gramBand A j) :
    (alN A+1) x ∈ gramBand A j := by
  intro i hi
  rw [gramBasis_diag,hx i hi,mul_zero]

theorem gramBand_norm (A : EndOp E) (j : ℝ) (hj:1≤j) (x:E) (hx:x∈gramBand A j) :
    ‖(alN A+1) x‖ ≤ (j+1)^2 * ‖x‖ := by
  have hsq : ‖(alN A+1) x‖^2 ≤ ((j+1)^2 * ‖x‖)^2 := by
    rw [← (gramBasis A).repr.norm_map ((alN A+1) x),← (gramBasis A).repr.norm_map x,
      EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [gramBasis_diag,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    by_cases hi : j^2 ≤ gramEigenvalues A i+1 ∧ gramEigenvalues A i+1 < (j+1)^2
    · have hnon : 0 ≤ gramEigenvalues A i+1 := (sq_nonneg j).trans hi.1
      rw [abs_of_nonneg hnon]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnon hi.2.le 2) (sq_nonneg _)
    · rw [hx i hi,norm_zero,zero_pow (by decide : 2≠0),mul_zero,mul_zero]
  exact le_of_sq_le_sq hsq (by positivity)

theorem gramBand_word_bound (A : EndOp E) (j : ℝ) (hj : 1≤j)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (w : List Bool) (x:E) (hx:x∈gramBand A j) :
    ‖alWord A w x‖ ≤ (j+1+4*(w.length:ℝ))^w.length*‖x‖ :=
  band_word_bound A (gramBand A j) j hj hIter
    (gramBand_invariant A j) (gramBand_norm A j hj) w.length w le_rfl x hx

#print axioms gramBand_word_bound
end
end YangEvenCuts
