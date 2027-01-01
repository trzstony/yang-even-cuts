import YangEvenCuts.WedgeRayleigh
import YangEvenCuts.CoordinateFrame
import Mathlib.Tactic.Linarith

/-! §5.1: exact contraction-list square norm and the Cauchy-Schwarz
cost of matched label losses.  The argument sums the full family rather
than using a dimension-dependent estimate on individual directions. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def partialContract {d h a : ℕ} (v : Form d (h+a)) (I : DetIndex d h) :
    Form d a := cutCoeff v I

theorem partialContract_inner {d h a : ℕ} (v : Form d (h+a))
    (I : DetIndex d h) (u : Form d a) :
    inner (wedge (detBasis I) u) v = inner u (partialContract v I) := by
  -- The coordinate formula is the adjoint of multiplication by an
  -- increasing determinant basis vector.
  rw [inner_wedge_eq_cut]
  unfold inner contraction partialContract
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  unfold detBasis
  rw [Finset.sum_eq_single I]
  · simp
  · intro K _ hk; simp [hk]
  · simp

theorem contraction_list_identity {d h a : ℕ} (v : Form d (h+a)) :
    ∑ I : DetIndex d h, normSq (partialContract v I) =
      ((h+a).choose h : ℝ) * normSq v := cutCoeff_total_normSq v

noncomputable def contractionLength {d h a : ℕ} (v : Form d (h+a)) (I : DetIndex d h) : ℝ :=
  Real.sqrt (normSq (partialContract v I))

theorem contractionLength_sq {d h a : ℕ} (v : Form d (h+a)) (I : DetIndex d h) :
    contractionLength v I ^ 2 = normSq (partialContract v I) := by
  exact Real.sq_sqrt (normSq_nonneg _)

theorem contraction_family_cost {d h a c : ℕ} (v : Form d (h+a)) (u : Form d (h+c))
    (e : DetIndex d h ≃ DetIndex d h) :
    (∑ I : DetIndex d h, contractionLength v I * contractionLength u (e I)) ≤
      Real.sqrt (((h+a).choose h : ℝ) * ((h+c).choose h : ℝ)) *
        Real.sqrt (normSq v) * Real.sqrt (normSq u) := by
  classical
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (contractionLength v) (fun I => contractionLength u (e I))
  simp only [contractionLength_sq] at hs
  have he : (∑ I : DetIndex d h, normSq (partialContract u (e I))) =
      ∑ I : DetIndex d h, normSq (partialContract u I) :=
    Fintype.sum_equiv e _ _ (fun I => rfl)
  rw [contraction_list_identity,he,contraction_list_identity] at hs
  have hnon : 0 ≤ Real.sqrt (((h+a).choose h : ℝ) * ((h+c).choose h : ℝ)) *
        Real.sqrt (normSq v) * Real.sqrt (normSq u) := by positivity
  apply le_of_sq_le_sq _ hnon
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ ((h+a).choose h : ℝ) * ((h+c).choose h : ℝ)),
    Real.sq_sqrt (normSq_nonneg v),Real.sq_sqrt (normSq_nonneg u)]
  convert hs using 1 <;> ring

#print axioms partialContract_inner
#print axioms contraction_family_cost
end YangEvenCuts
