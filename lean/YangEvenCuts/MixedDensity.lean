import YangEvenCuts.WedgeRayleigh
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Physical density matrices: the finite PSD decomposition step.
We use Mathlib's spectral theorem, independently applying the mathematical
decomposition strategy used in the public B26 work of Brett Kuprel. -/
namespace YangEvenCuts
open scoped BigOperators ComplexOrder

/-- Every positive trace-one matrix on the determinant space is a finite
sum of outer products with total squared norm one. No purity assumption. -/
theorem density_decompose {d k : ℕ} (ρ : Matrix (DetIndex d k) (DetIndex d k) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ (m : ℕ) (v : Fin m → Form d k),
      ρ = ∑ i, Matrix.vecMulVec (v i) (star (v i)) ∧
      ∑ i, normSq (v i) = 1 := by
  classical
  obtain ⟨m,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  refine ⟨m,v,hv,?_⟩
  have h : ρ.trace = ((∑ i, normSq (v i) : ℝ) : ℂ) := by
    rw [hv, Matrix.trace_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold Matrix.trace normSq
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro I _
    simp [Matrix.vecMulVec, Matrix.diag, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [ht] at h
  exact Complex.ofReal_injective (by simpa using h.symm : ((∑ i, normSq (v i) : ℝ) : ℂ) = (1 : ℝ))

/-- The rescaled determinant-coordinate reduction, defined on every
matrix independently of any decomposition or purification. -/
noncomputable def mixedCutRDM {d k l : ℕ} (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ) :
    Matrix (DetIndex d k) (DetIndex d k) ℂ :=
  fun I I' => ∑ J : DetIndex d l,
    if h : Disjoint I.val J.val then
      if h' : Disjoint I'.val J.val then
        shuffleSign I.val J.val * ρ (cutUnion ⟨(I,J),h⟩) (cutUnion ⟨(I',J),h'⟩) *
          star (shuffleSign I'.val J.val)
      else 0
    else 0

theorem mixedCutRDM_sum {d k l : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ) :
    mixedCutRDM (∑ a, ρ a) = ∑ a, mixedCutRDM (ρ a) := by
  classical
  ext I I'
  simp only [mixedCutRDM,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  by_cases h : Disjoint I.val J.val <;> by_cases h' : Disjoint I'.val J.val <;>
    simp [h,h',Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]

noncomputable def pureCutMatrix {d k l : ℕ} (v : Form d (k+l)) :
    Matrix (DetIndex d k) (DetIndex d k) ℂ := pureCutRDM v

theorem mixedCutRDM_rankOne {d k l : ℕ} (v : Form d (k+l)) :
    mixedCutRDM (Matrix.vecMulVec v (star v)) = pureCutMatrix v := by
  classical
  ext I I'
  unfold mixedCutRDM pureCutMatrix pureCutRDM
  apply Finset.sum_congr rfl
  intro J _
  by_cases h : Disjoint I.val J.val <;> by_cases h' : Disjoint I'.val J.val <;>
    simp [h,h',cutCoeff,Matrix.vecMulVec,star_mul] <;> ring

theorem pureCut_matrix_posSemidef {d k l : ℕ} (v : Form d (k+l)) :
    (pureCutMatrix v).PosSemidef := by
  classical
  let a (J : DetIndex d l) (I : DetIndex d k) := cutCoeff v I J
  have h : pureCutMatrix v =
      ∑ J, Matrix.vecMulVec (a J) (star (a J)) := by
    ext I I'
    simp [pureCutMatrix,pureCutRDM,a,Matrix.sum_apply,Matrix.vecMulVec]
  rw [h]
  exact Matrix.posSemidef_sum _ fun J _ => Matrix.posSemidef_vecMulVec_self_star (a J)

theorem mixedCut_positive_trace {d k l : ℕ} (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (mixedCutRDM ρ).PosSemidef ∧
    (mixedCutRDM ρ).trace.re = (k+l).choose k := by
  obtain ⟨m,v,hv,hvnorm⟩ := density_decompose ρ hp ht
  rw [hv,mixedCutRDM_sum]
  simp only [mixedCutRDM_rankOne]
  constructor
  · exact Matrix.posSemidef_sum _ fun i _ => pureCut_matrix_posSemidef (v i)
  · rw [Matrix.trace_sum,Complex.re_sum]
    simp only [Matrix.trace,Complex.re_sum,Matrix.diag,pureCutMatrix]
    simp only [pureCutRDM_trace,← Finset.mul_sum,hvnorm,mul_one]

noncomputable def densityQuad {ι : Type*} [Fintype ι]
    (ρ : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (∑ I, ∑ J, star (x I) * ρ I J * x J).re

theorem densityQuad_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    densityQuad (∑ a, ρ a) x = ∑ a, densityQuad (ρ a) x := by
  unfold densityQuad
  simp only [Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul,Complex.re_sum]
  calc
    (∑ I, ∑ J, ∑ a, (star (x I) * ρ a I J * x J).re) =
      ∑ I, ∑ a, ∑ J, (star (x I) * ρ a I J * x J).re := by
        apply Finset.sum_congr rfl
        intro I _
        exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- A wedge norm upper bound, once proved for unit forms, controls the
quadratic form of every pure input, even unnormalized. -/
theorem pureCut_bound_of_wedge {d k l : ℕ} {B : ℝ} (hl : l ≤ d)
    (hB : ∀ x : Form d k, ∀ y : Form d l, IsUnit x → IsUnit y → normSq (wedge x y) ≤ B)
    (v : Form d (k+l)) (x : Form d k) (hx : IsUnit x) :
    densityQuad (pureCutMatrix v) x ≤ B * normSq v := by
  obtain ⟨y,hy,he⟩ := (pureCutRDM_variational v x hl).2
  change ‖inner (wedge x y) v‖^2 = densityQuad (pureCutMatrix v) x at he
  rw [← he]
  exact (inner_normSq_le (wedge x y) v).trans
    (mul_le_mul_of_nonneg_right (hB x y hx hy) (normSq_nonneg v))

/-- The extension from unit-pure wedge bounds to *all* positive
trace-one operators on the exterior space. The only mathematical premise
is the wedge bound itself, whose proof is separate. -/
theorem mixedCut_bound_of_wedge {d k l : ℕ} {B : ℝ} (hl : l ≤ d)
    (hB : ∀ x : Form d k, ∀ y : Form d l, IsUnit x → IsUnit y → normSq (wedge x y) ≤ B)
    (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ) (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (x : Form d k) (hx : IsUnit x) :
    densityQuad (mixedCutRDM ρ) x ≤ B := by
  obtain ⟨m,v,hv,hvnorm⟩ := density_decompose ρ hp ht
  rw [hv,mixedCutRDM_sum,densityQuad_sum]
  simp only [mixedCutRDM_rankOne]
  calc
    _ ≤ ∑ i, B * normSq (v i) := Finset.sum_le_sum fun i _ =>
      pureCut_bound_of_wedge hl hB (v i) x hx
    _ = B := by rw [← Finset.mul_sum,hvnorm,mul_one]

#print axioms density_decompose
#print axioms mixedCut_positive_trace
#print axioms mixedCut_bound_of_wedge
end YangEvenCuts
