import YangEvenCuts.CutSplits
import YangEvenCuts.Statements
import Mathlib.Tactic.Linarith

/-! Finite complex Gram matrices and the Rayleigh variational identity.
The physical antisymmetrization-to-partial-trace bridge remains separate. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def gramQuad {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → ℂ) (x : X → ℂ) : ℂ :=
  ∑ i, ∑ k, star (x i) * (∑ j, A i j * star (A k j)) * x k

noncomputable def contraction {X Y : Type*} [Fintype X] (A : X → Y → ℂ)
    (x : X → ℂ) (j : Y) : ℂ := ∑ i, star (x i) * A i j

/-- Direct coordinate proof of x*AA*x = ||A*x||² (in the equivalent
conjugated column convention). -/
theorem gramQuad_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → ℂ) (x : X → ℂ) :
    gramQuad A x = ∑ j, (‖contraction A x j‖^2 : ℝ) := by
  classical
  unfold gramQuad
  calc
    (∑ i, ∑ k, star (x i) * (∑ j, A i j * star (A k j)) * x k) =
      ∑ i, ∑ k, ∑ j, star (x i) * (A i j * star (A k j)) * x k := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ j, ∑ k, star (x i) * (A i j * star (A k j)) * x k := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
    _ = ∑ j, ∑ i, ∑ k, star (x i) * (A i j * star (A k j)) * x k := by
        rw [Finset.sum_comm]
    _ = ∑ j, contraction A x j * star (contraction A x j) := by
        apply Finset.sum_congr rfl; intro j _
        unfold contraction
        rw [star_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        simp only [star_mul, star_star]
        ring
    _ = ∑ j, (‖contraction A x j‖^2 : ℝ) := by
        simp [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

theorem gramQuad_nonnegative {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → ℂ) (x : X → ℂ) :
    0 ≤ (gramQuad A x).re := by
  rw [gramQuad_eq, Complex.ofReal_re]
  positivity

/-- Positivity of the determinant Gram matrix of an arbitrary pure vector,
including unnormalized inputs. -/
theorem pureCutRDM_positive {d k l : ℕ} (ψ : Form d (k+l)) (x : Form d k) :
    0 ≤ (∑ I, ∑ J, star (x I) * pureCutRDM ψ I J * x J).re :=
  gramQuad_nonnegative (cutCoeff ψ) x

theorem pureCutRDM_quad {d k l : ℕ} (ψ : Form d (k+l)) (x : Form d k) :
    (∑ I, ∑ J, star (x I) * pureCutRDM ψ I J * x J).re =
      normSq (contraction (cutCoeff ψ) x) := by
  change (gramQuad (cutCoeff ψ) x).re = _
  rw [gramQuad_eq, Complex.ofReal_re]
  rfl

/-- Cauchy--Schwarz in the determinant coordinate Hilbert metric. -/
theorem inner_normSq_le {d k : ℕ} (x y : Form d k) :
    ‖inner x y‖^2 ≤ normSq x * normSq y := by
  have h : ‖inner x y‖ ≤ ∑ I, ‖x I‖ * ‖y I‖ := by
    unfold inner
    simpa [norm_mul] using norm_sum_le (Finset.univ : Finset (DetIndex d k))
      (fun I => star (x I)*y I)
  have hn : 0 ≤ ∑ I, ‖x I‖ * ‖y I‖ := by positivity
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun I => ‖x I‖) (fun I => ‖y I‖))

theorem normSq_eq_zero_iff {d k : ℕ} (x : Form d k) : normSq x = 0 ↔ ∀ I, x I = 0 := by
  unfold normSq
  constructor
  · intro h I
    have hi := Finset.single_le_sum (f := fun I => ‖x I‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
    rw [h] at hi
    have hn : ‖x I‖ = 0 := by nlinarith [norm_nonneg (x I)]
    exact norm_eq_zero.mp hn
  · intro h
    simp [h]

theorem normForm_unit {d k : ℕ} (x : Form d k) (hx : 0 < normSq x) :
    IsUnit (normForm x) := by
  have hs : Real.sqrt (normSq x) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
  unfold IsUnit normForm
  unfold normSq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hx.le,
    ← Finset.mul_sum]
  change (Real.sqrt (normSq x)^2)⁻¹ * normSq x = 1
  rw [Real.sq_sqrt hx.le]
  field_simp

/-- A normalized nonzero vector realizes equality in Cauchy--Schwarz. -/
theorem inner_normalized_sq {d k : ℕ} (x : Form d k) (hx : 0 < normSq x) :
    ‖inner (normForm x) x‖^2 = normSq x := by
  have hs : Real.sqrt (normSq x) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
  have he : inner (normForm x) x = (Real.sqrt (normSq x) : ℂ) := by
    unfold inner normForm
    symm
    have he' : (∑ I, star ((((Real.sqrt (normSq x))⁻¹ : ℝ) : ℂ)*x I)*x I) =
        (((Real.sqrt (normSq x))⁻¹ : ℝ) : ℂ)*(normSq x : ℂ) := by
      unfold normSq
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      simp only [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        ← Complex.ofReal_pow]
      rw [mul_comm ((starRingEnd ℂ) (x I)), mul_assoc, Complex.conj_mul']
      simp [← Complex.ofReal_pow]
    rw [he']
    have he'' : (Real.sqrt (normSq x))⁻¹ * normSq x = Real.sqrt (normSq x) := by
      field_simp
      exact (Real.sq_sqrt hx.le).symm
    exact_mod_cast he''.symm
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hx.le]

/-- Exact optimization of a linear functional on the unit sphere, stated
as an attaining upper bound (including the zero-functional case). -/
theorem inner_square_max {d k : ℕ} (v : Form d k) (hk : k ≤ d) :
    (∀ y : Form d k, IsUnit y → ‖inner y v‖^2 ≤ normSq v) ∧
      ∃ y : Form d k, IsUnit y ∧ ‖inner y v‖^2 = normSq v := by
  constructor
  · intro y hy
    have h := inner_normSq_le y v
    unfold IsUnit at hy
    simpa [hy] using h
  · have h0 := normSq_nonneg v
    rcases eq_or_lt_of_le h0 with hz | hp
    · have hx := (normSq_eq_zero_iff v).mp hz.symm
      refine ⟨flatPaired d k, flatPaired_unit hk, ?_⟩
      simp [inner, hx, hz.symm]
    · exact ⟨normForm v, normForm_unit v hp, inner_normalized_sq v hp⟩

#print axioms gramQuad_eq
#print axioms pureCutRDM_positive
#print axioms pureCutRDM_quad
#print axioms inner_square_max
end YangEvenCuts
