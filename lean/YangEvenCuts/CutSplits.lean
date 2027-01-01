import YangEvenCuts.Foundations

/-! Exact combinatorics of the determinant cut, §1 Corollary 1.2.
A split consists of disjoint increasing determinant indices. These
equivalences are the finite-dimensional counting part of the normalized
antisymmetric tensor embedding. -/
namespace YangEvenCuts

open scoped BigOperators

abbrev DisjointCut (d k l : ℕ) :=
  {p : DetIndex d k × DetIndex d l // Disjoint p.1.val p.2.val}

abbrev CutsOf {d k l : ℕ} (K : DetIndex d (k+l)) :=
  {I : Finset (Fin d) // I ∈ K.val.powersetCard k}

def cutUnion {d k l : ℕ} (c : DisjointCut d k l) : DetIndex d (k+l) :=
  ⟨c.val.1.val ∪ c.val.2.val, by
    rw [Finset.card_union_of_disjoint c.property, c.val.1.property, c.val.2.property]⟩

def cutLeft {d k l : ℕ} (c : DisjointCut d k l) : CutsOf (cutUnion c) :=
  ⟨c.val.1.val, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_union_left, c.val.1.property⟩⟩

def cutFromSubset {d k l : ℕ} (K : DetIndex d (k+l)) (I : CutsOf K) : DisjointCut d k l :=
  ⟨(⟨I.val, (Finset.mem_powersetCard.mp I.property).2⟩,
    ⟨K.val \ I.val, by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp I.property).1,
        K.property, (Finset.mem_powersetCard.mp I.property).2]
      omega⟩), Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)⟩

/-- In an ordered split, the right determinant is exactly the complement
of the left determinant inside the union. -/
theorem split_sdiff {d k l : ℕ} (c : DisjointCut d k l) :
    (cutUnion c).val \ c.val.1.val = c.val.2.val := by
  ext i
  constructor
  · intro h
    rcases Finset.mem_sdiff.mp h with ⟨hi, hni⟩
    exact (Finset.mem_union.mp hi).resolve_left hni
  · intro h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h,
      fun hl => Finset.disjoint_left.mp c.property hl h⟩

/-- Any fixed (k+l)-particle determinant has exactly choose(k+l,k)
ways to choose its k-particle determinant on the first side. -/
theorem cutsOf_card {d k l : ℕ} (K : DetIndex d (k+l)) :
    Fintype.card (CutsOf K) = (k+l).choose k := by
  change Fintype.card (K.val.powersetCard k) = (k+l).choose k
  rw [Fintype.card_coe, Finset.card_powersetCard, K.property]

/-- Bijection between disjoint ordered determinant pairs and a determinant
with a chosen first subset. -/
def splitEquiv (d k l : ℕ) :
    DisjointCut d k l ≃ Σ K : DetIndex d (k+l), CutsOf K where
  toFun c := ⟨cutUnion c, cutLeft c⟩
  invFun s := cutFromSubset s.1 s.2
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      exact split_sdiff c
  right_inv s := by
    rcases s with ⟨K, I⟩
    have hK : cutUnion (cutFromSubset K I) = K := by
      apply Subtype.ext
      change I.val ∪ (K.val \ I.val) = K.val
      exact Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp I.property).1
    apply Sigma.ext hK
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      change x ∈ (cutUnion (cutFromSubset K I)).val.powersetCard k ↔ x ∈ K.val.powersetCard k
      rw [hK])).2
    rfl

theorem shuffle_norm {d : ℕ} (I J : Finset (Fin d)) :
    ‖shuffleSign I J‖ = 1 := by
  simp [shuffleSign, norm_pow]

/-- Coefficient matrix A of a pure state, with increasing determinant
sign. It is zero when the two determinant lists overlap. -/
noncomputable def cutCoeff {d k l : ℕ} (ψ : Form d (k+l))
    (I : DetIndex d k) (J : DetIndex d l) : ℂ :=
  if h : Disjoint I.val J.val then
    shuffleSign I.val J.val * ψ (cutUnion ⟨(I,J), h⟩)
  else 0

theorem cutCoeff_normSq {d k l : ℕ} (ψ : Form d (k+l)) (c : DisjointCut d k l) :
    ‖cutCoeff ψ c.val.1 c.val.2‖^2 = ‖ψ (cutUnion c)‖^2 := by
  simp [cutCoeff, c.property, norm_mul, shuffle_norm]

/-- Exact pure-state coefficient mass. This is the square-root binomial
normalization factor across the cut, before identifying the entire map with
the physical normalized antisymmetric tensor embedding. -/
theorem cutCoeff_total_normSq {d k l : ℕ} (ψ : Form d (k+l)) :
    (∑ I : DetIndex d k, ∑ J : DetIndex d l, ‖cutCoeff ψ I J‖^2) =
      ((k+l).choose k : ℝ) * normSq ψ := by
  classical
  let f : DetIndex d k × DetIndex d l → ℝ :=
    fun p => ‖cutCoeff ψ p.1 p.2‖^2
  let P : DetIndex d k × DetIndex d l → Prop :=
    fun p => Disjoint p.1.val p.2.val
  calc
    (∑ I : DetIndex d k, ∑ J : DetIndex d l, ‖cutCoeff ψ I J‖^2) = ∑ p, f p :=
      (Fintype.sum_prod_type f).symm
    _ = ∑ c : DisjointCut d k l, f c.val := by
      have ht := Fintype.sum_subtype_add_sum_subtype P f
      have hz : (∑ c : {p // ¬P p}, f c.val) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        simp [f, cutCoeff, show ¬Disjoint c.val.1.val c.val.2.val from c.property]
      rw [hz, add_zero] at ht
      exact ht.symm
    _ = ∑ c : DisjointCut d k l, ‖ψ (cutUnion c)‖^2 := by
      apply Finset.sum_congr rfl
      intro c _
      exact cutCoeff_normSq ψ c
    _ = ∑ s : (Σ K : DetIndex d (k+l), CutsOf K), ‖ψ s.fst‖^2 := by
      apply Fintype.sum_equiv (splitEquiv d k l)
      intro c
      rfl
    _ = ∑ K : DetIndex d (k+l), ∑ _ : CutsOf K, ‖ψ K‖^2 :=
      Fintype.sum_sigma _
    _ = ((k+l).choose k : ℝ) * normSq ψ := by
      simp only [Finset.sum_const, Finset.card_univ, cutsOf_card, nsmul_eq_mul, normSq]
      rw [Finset.mul_sum]

/-- Cut coefficients after the normalized exterior-to-tensor isometry
across the cut. The identity with the antisymmetrization over all particle
factors remains an explicit separate obligation. -/
noncomputable def normalizedCutCoeff {d k l : ℕ} (ψ : Form d (k+l))
    (I : DetIndex d k) (J : DetIndex d l) : ℂ :=
  (((Real.sqrt ((k+l).choose k : ℝ))⁻¹ : ℝ) : ℂ) * cutCoeff ψ I J

/-- The normalized determinant cut preserves squared Hilbert norm. -/
theorem normalizedCut_normSq {d k l : ℕ} (ψ : Form d (k+l)) :
    (∑ I : DetIndex d k, ∑ J : DetIndex d l, ‖normalizedCutCoeff ψ I J‖^2) =
      normSq ψ := by
  have hc : (0 : ℝ) < (k+l).choose k := by
    exact_mod_cast Nat.choose_pos (show k ≤ k+l by omega)
  simp only [normalizedCutCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hc.le,
    ← Finset.mul_sum]
  rw [cutCoeff_total_normSq]
  field_simp

/-- Rescaled pure-state reduced density operator in determinant coordinates:
the Gram matrix AA*. -/
noncomputable def pureCutRDM {d k l : ℕ} (ψ : Form d (k+l)) :
    DetIndex d k → DetIndex d k → ℂ :=
  fun I I' => ∑ J : DetIndex d l, cutCoeff ψ I J * star (cutCoeff ψ I' J)

/-- Its trace is exactly choose(k+l,k) times the input squared norm. -/
theorem pureCutRDM_trace {d k l : ℕ} (ψ : Form d (k+l)) :
    ∑ I : DetIndex d k, (pureCutRDM ψ I I).re =
      ((k+l).choose k : ℝ) * normSq ψ := by
  simp only [pureCutRDM, Complex.re_sum, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact cutCoeff_total_normSq ψ

#print axioms cutsOf_card
#print axioms split_sdiff
#print axioms splitEquiv
#print axioms shuffle_norm
#print axioms cutCoeff_normSq
#print axioms cutCoeff_total_normSq
#print axioms normalizedCut_normSq
#print axioms pureCutRDM_trace

end YangEvenCuts
