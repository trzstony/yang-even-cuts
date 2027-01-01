import YangEvenCuts.GramRayleigh

/-! Exact variational wedge formula for the determinant-coordinate pure
reduced density matrix; these assertions require no Yang upper estimate. -/
namespace YangEvenCuts
open scoped BigOperators

theorem star_shuffleSign {d : ℕ} (I J : Finset (Fin d)) :
    star (shuffleSign I J) = shuffleSign I J := by
  simp [shuffleSign, star_pow]

theorem inner_wedge_eq_cut {d k l : ℕ} (x : Form d k) (y : Form d l)
    (ψ : Form d (k+l)) :
    inner (wedge x y) ψ = inner y (contraction (cutCoeff ψ) x) := by
  classical
  let f (K : DetIndex d (k+l)) (I : DetIndex d k) (J : DetIndex d l) :=
    if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val
    then shuffleSign I.val J.val * x I * y J else 0
  have hsingle (I : DetIndex d k) (J : DetIndex d l) :
      (∑ K, star (f K I J) * ψ K) =
        star (y J) * star (x I) * cutCoeff ψ I J := by
    by_cases h : Disjoint I.val J.val
    · let K₀ : DetIndex d (k+l) := cutUnion ⟨(I,J),h⟩
      rw [Finset.sum_eq_single K₀]
      · change star (f K₀ I J) * ψ K₀ = _
        unfold f cutCoeff
        rw [dif_pos h, if_pos ⟨h,rfl⟩]
        simp only [star_mul, star_shuffleSign]
        ring
      · intro K _ hne
        have hne' : I.val ∪ J.val ≠ K.val := fun he => hne (Subtype.ext he.symm)
        simp [f, hne']
      · simp
    · unfold cutCoeff
      rw [dif_neg h]
      simp [f,h]
  calc
    inner (wedge x y) ψ = ∑ K, ∑ I, ∑ J, star (f K I J) * ψ K := by
      unfold inner wedge
      simp only [f, star_sum, Finset.sum_mul]
    _ = ∑ I, ∑ K, ∑ J, star (f K I J) * ψ K := by rw [Finset.sum_comm]
    _ = ∑ I, ∑ J, ∑ K, star (f K I J) * ψ K := by
      apply Finset.sum_congr rfl
      intro I _
      rw [Finset.sum_comm]
    _ = ∑ I, ∑ J, star (y J) * star (x I) * cutCoeff ψ I J := by
      simp only [hsingle]
    _ = ∑ J, ∑ I, star (y J) * star (x I) * cutCoeff ψ I J := by
      rw [Finset.sum_comm]
    _ = inner y (contraction (cutCoeff ψ) x) := by
      unfold inner contraction
      apply Finset.sum_congr rfl
      intro J _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      ring

/-- Eq. (1.2): the pure cut quadratic form is the maximum squared overlap
with a wedge x∧y over unit complementary vectors y. This is exact in
determinant coordinates. -/
theorem pureCutRDM_variational {d k l : ℕ} (ψ : Form d (k+l)) (x : Form d k)
    (hl : l ≤ d) :
    let q := (∑ I, ∑ J, star (x I) * pureCutRDM ψ I J * x J).re
    (∀ y : Form d l, IsUnit y → ‖inner (wedge x y) ψ‖^2 ≤ q) ∧
      ∃ y : Form d l, IsUnit y ∧ ‖inner (wedge x y) ψ‖^2 = q := by
  dsimp
  have hquad := pureCutRDM_quad ψ x
  dsimp at hquad
  rw [hquad]
  have h := inner_square_max (contraction (cutCoeff ψ) x) hl
  constructor
  · intro y hy
    rw [inner_wedge_eq_cut]
    exact h.1 y hy
  · obtain ⟨y,hy,he⟩ := h.2
    exact ⟨y,hy,by rw [inner_wedge_eq_cut,he]⟩

#print axioms inner_wedge_eq_cut
#print axioms pureCutRDM_variational
end YangEvenCuts
