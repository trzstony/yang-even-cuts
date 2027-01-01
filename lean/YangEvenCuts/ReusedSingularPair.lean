import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Selected MIT-licensed lemmas from Damian Gallardo Loya, yang-conjecture,
lean/YangRDM/PairNormal.lean at d466d89e772fe32de65916fec4bd70261febaaca.
Ported to Lean 4.36.0: imports narrowed and namespace adapted. See
THIRD_PARTY/Gallardo-LICENSE.md. No numerical certificate or Yang bound imported.
-/
namespace YangEvenCuts.Reused
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder in
/-- a nonzero antisymmetric matrix has a pair of orthonormal singular vectors -/
theorem exists_pair {V : ι → ι → ℂ} (hV : ∀ i j, V i j = - V j i) (h0 : V ≠ 0) :
    ∃ (x y : ι → ℂ) (μ : ℝ), 0 < μ ∧ (∑ i, (starRingEnd ℂ) (x i) * x i = 1) ∧
      (∑ i, (starRingEnd ℂ) (y i) * y i = 1) ∧ (∑ i, (starRingEnd ℂ) (x i) * y i = 0) ∧
      (∀ i, ∑ j, V i j * x j = μ * (starRingEnd ℂ) (y i)) ∧
      (∀ i, ∑ j, V i j * y j = - (μ * (starRingEnd ℂ) (x i))) := by
  let A : Matrix ι ι ℂ := Matrix.of V
  have hA0 : A ≠ 0 := fun h => h0 (by funext i j; exact congrFun (congrFun h i) j)
  have hG0 : A.conjTranspose * A ≠ 0 := fun h => hA0 (Matrix.conjTranspose_mul_self_eq_zero.mp h)
  obtain ⟨w, t, ht, hw, hGw⟩ := (Matrix.isHermitian_conjTranspose_mul_self A).exists_eigenvector_of_ne_zero hG0
  -- normalise
  have hNpos : 0 < ∑ i, ‖w i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, ?_⟩
    have : 0 < ‖w i‖ := norm_pos_iff.mpr hi
    positivity
  set s := √(∑ i, ‖w i‖ ^ 2) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hNpos
  have hs2 : s ^ 2 = ∑ i, ‖w i‖ ^ 2 := Real.sq_sqrt hNpos.le
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  let x : ι → ℂ := fun i => (s : ℂ)⁻¹ * w i
  let z : ι → ℂ := fun i => ∑ j, V i j * x j
  have hx1 : ∑ i, (starRingEnd ℂ) (x i) * x i = 1 := by
    have e : ∀ i, (starRingEnd ℂ) (x i) * x i = (((s ^ 2)⁻¹ * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      simp only [x, Complex.conj_mul', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hspos.le]
      push_cast; ring
    simp only [e]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← hs2, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  have hGx : ∀ i, ∑ k, (starRingEnd ℂ) (V k i) * z k = (t : ℂ) * x i := by
    intro i
    have h1 := congrFun hGw i
    rw [← Matrix.mulVec_mulVec] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.smul_apply, Complex.real_smul] at h1
    have e2 : ∀ k, z k = (s : ℂ)⁻¹ * ∑ j, A k j * w j := by
      intro k
      simp only [z, x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [A, Matrix.of_apply]; ring
    simp only [e2, x]
    calc ∑ k, (starRingEnd ℂ) (V k i) * ((s : ℂ)⁻¹ * ∑ j, A k j * w j)
        = (s : ℂ)⁻¹ * ∑ k, star (A k i) * ∑ j, A k j * w j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp only [A, Matrix.of_apply, Complex.star_def]; ring
      _ = _ := by rw [h1]; ring
  have hz2 : ∑ k, (starRingEnd ℂ) (z k) * z k = (t : ℂ) := by
    have e1 : ∑ i, (starRingEnd ℂ) (x i) * ((t : ℂ) * x i) = (t : ℂ) := by
      calc ∑ i, (starRingEnd ℂ) (x i) * ((t : ℂ) * x i) = (t : ℂ) * ∑ i, (starRingEnd ℂ) (x i) * x i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hx1, mul_one]
    rw [← e1]
    simp only [← hGx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (starRingEnd ℂ) (z k) = ∑ i, (starRingEnd ℂ) (V k i) * (starRingEnd ℂ) (x i) := by
      simp only [z, map_sum, map_mul]
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htpos : 0 < t := by
    have e1 : ((∑ k, ‖z k‖ ^ 2 : ℝ) : ℂ) = (t : ℂ) := by
      rw [← hz2]; push_cast
      exact Finset.sum_congr rfl fun k _ => (Complex.conj_mul' _).symm
    have e2 : ∑ k, ‖z k‖ ^ 2 = t := by exact_mod_cast e1
    have e3 : 0 ≤ ∑ k, ‖z k‖ ^ 2 := Finset.sum_nonneg fun k _ => by positivity
    exact lt_of_le_of_ne (e2 ▸ e3) (Ne.symm ht)
  set μ := √t with hμ
  have hμpos : 0 < μ := Real.sqrt_pos.mpr htpos
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have hμ2 : (μ : ℂ) * μ = (t : ℂ) := by
    have := Real.mul_self_sqrt htpos.le
    exact_mod_cast this
  refine ⟨x, fun i => (μ : ℂ)⁻¹ * (starRingEnd ℂ) (z i), μ, hμpos, hx1, ?_, ?_, ?_, ?_⟩
  · have e : ∀ i, (starRingEnd ℂ) ((μ : ℂ)⁻¹ * (starRingEnd ℂ) (z i)) * ((μ : ℂ)⁻¹ * (starRingEnd ℂ) (z i))
        = (t : ℂ)⁻¹ * ((starRingEnd ℂ) (z i) * z i) := by
      intro i
      rw [map_mul (starRingEnd ℂ), map_inv₀, Complex.conj_ofReal, Complex.conj_conj, ← hμ2, mul_inv]; ring
    simp only [e]
    rw [← Finset.mul_sum, hz2, inv_mul_cancel₀]
    exact_mod_cast htpos.ne'
  · have e0 : ∑ i, x i * z i = 0 := by
      have e1 : ∑ i, x i * z i = ∑ i, ∑ j, V i j * (x i * x j) := by
        simp only [z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ i, x i * z i = - ∑ i, x i * z i := by
        nth_rewrite 1 [e1]
        rw [Finset.sum_comm, e1, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hV j i]; ring
      have e3 : (2 : ℂ) * ∑ i, x i * z i = 0 := by linear_combination e2
      exact (mul_eq_zero.mp e3).resolve_left two_ne_zero
    have e4 : ∑ i, (starRingEnd ℂ) (x i) * ((μ : ℂ)⁻¹ * (starRingEnd ℂ) (z i))
        = (μ : ℂ)⁻¹ * (starRingEnd ℂ) (∑ i, x i * z i) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul (starRingEnd ℂ) (x i) (z i)]; ring
    rw [e4, e0, map_zero, mul_zero]
  · intro i
    rw [map_mul (starRingEnd ℂ), map_inv₀, Complex.conj_ofReal, Complex.conj_conj, ← mul_assoc, mul_inv_cancel₀ hμC,
      one_mul]
  · intro i
    have e1 : ∑ j, V i j * ((μ : ℂ)⁻¹ * (starRingEnd ℂ) (z j))
        = - ((μ : ℂ)⁻¹ * (starRingEnd ℂ) (∑ k, (starRingEnd ℂ) (V k i) * z k)) := by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul (starRingEnd ℂ), Complex.conj_conj, hV i j]; ring
    rw [e1, hGx, map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← hμ2]
    field_simp

/-- two orthonormal vectors are rows of a unitary matrix -/
theorem exists_frame {x y : ι → ℂ} (hx : ∑ i, (starRingEnd ℂ) (x i) * x i = 1)
    (hy : ∑ i, (starRingEnd ℂ) (y i) * y i = 1) (hxy : ∑ i, (starRingEnd ℂ) (x i) * y i = 0)
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    ∃ U : ι → ι → ℂ, (∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) ∧
      (∀ p q, ∑ i, U p i * (starRingEnd ℂ) (U q i) = if p = q then 1 else 0) ∧
      (∀ i, (starRingEnd ℂ) (U i₀ i) = x i) ∧ (∀ i, (starRingEnd ℂ) (U i₁ i) = y i) := by
  let X : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let Y : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have inn : ∀ f g : EuclideanSpace ℂ ι, inner ℂ f g = ∑ i, (starRingEnd ℂ) (f i) * g i := by
    intro f g
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply, mul_comm]
  have hXX : inner ℂ X X = 1 := by rw [inn]; exact hx
  have hYY : inner ℂ Y Y = 1 := by rw [inn]; exact hy
  have hXY : inner ℂ X Y = 0 := by rw [inn]; exact hxy
  have hYX : inner ℂ Y X = 0 := by rw [← inner_conj_symm, hXY, map_zero]
  let v : ι → EuclideanSpace ℂ ι := fun p => if p = i₀ then X else Y
  have hv0 : v i₀ = X := ite_eq_left rfl
  have hv1 : v i₁ = Y := ite_eq_right hne.symm
  have hv : Orthonormal ℂ (({i₀, i₁} : Set ι).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rw [hv0, hXX, ite_eq_left rfl]
    · rw [Set.mem_singleton_iff] at hq; subst hq; rw [hv0, hv1, hXY, ite_eq_right hne]
    · rw [Set.mem_singleton_iff] at hp; subst hp; rw [hv0, hv1, hYX, ite_eq_right hne.symm]
    · rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq; rw [hv1, hYY, ite_eq_left rfl]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h1 : ∀ p q, ∑ i, (starRingEnd ℂ) (b p i) * b q i = if p = q then 1 else 0 := by
    intro p q; rw [← inn]; exact orthonormal_iff_ite.mp b.orthonormal p q
  -- a left inverse of a square matrix is a right inverse
  have h2 : ∀ i j, ∑ p, b p i * (starRingEnd ℂ) (b p j) = if i = j then 1 else 0 := by
    let B : Matrix ι ι ℂ := Matrix.of fun p i => (starRingEnd ℂ) (b p i)
    let C : Matrix ι ι ℂ := Matrix.of fun i q => b q i
    have hBC : B * C = 1 := by
      ext p q
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact h1 p q
    have hCB : C * B = 1 := mul_eq_one_comm.mp hBC
    intro i j
    have := congrFun (congrFun hCB i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  refine ⟨fun p i => (starRingEnd ℂ) (b p i), ?_, ?_, ?_, ?_⟩
  · intro i j; simp only [Complex.conj_conj]; exact h2 i j
  · intro p q; simp only [Complex.conj_conj]; exact h1 p q
  · intro i; rw [Complex.conj_conj, hb i₀ (Set.mem_insert _ _), hv0]
  · intro i; rw [Complex.conj_conj, hb i₁ (Set.mem_insert_of_mem _ rfl), hv1]


#print axioms exists_pair
#print axioms exists_frame

/-- Isolate a positive singular pair by a unitary congruence. Adapted
from the normal-form portion of Gallardo Loya's MIT PairNormal.lean,
with the operator-bound dependencies removed. -/
noncomputable def rot2 (U V : ι → ι → ℂ) (p q : ι) : ℂ :=
  ∑ j, (starRingEnd ℂ) (U q j) * ∑ i, (starRingEnd ℂ) (U p i) * V i j


theorem exists_isolated_plane {V : ι → ι → ℂ}
    (hV : ∀ i j, V i j = - V j i) (h0 : V ≠ 0)
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) :
    ∃ (U : ι → ι → ℂ) (μ : ℝ),
      0 < μ ∧
      (∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) ∧
      (∀ p q, ∑ i, U p i * (starRingEnd ℂ) (U q i) = if p = q then 1 else 0) ∧
      (∀ p q, rot2 U V p q = - rot2 U V q p) ∧
      (∀ q, rot2 U V i₀ q = if q = i₁ then - (μ : ℂ) else 0) ∧
      (∀ q, rot2 U V i₁ q = if q = i₀ then (μ : ℂ) else 0) := by
  obtain ⟨x, y, μ, hμ, hx, hy, hxy, hVx, hVy⟩ := exists_pair hV h0
  obtain ⟨U, hU, hU', hU0, hU1⟩ := exists_frame hx hy hxy hne
  set W := rot2 U V with hW
  have hWa : ∀ p q, W p q = - W q p := by
    intro p q
    simp only [hW, rot2, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hV i j]; ring
  -- the rows `i₀` and `i₁` of the rotated matrix
  have orth : ∀ p q, ∑ j, (starRingEnd ℂ) (U q j) * U p j = if p = q then 1 else 0 := by
    intro p q; rw [← hU' p q]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have row0 : ∀ q, W i₀ q = if q = i₁ then - (μ : ℂ) else 0 := by
    intro q
    have e1 : ∀ j, ∑ i, (starRingEnd ℂ) (U i₀ i) * V i j = - ((μ : ℂ) * U i₁ j) := by
      intro j
      have : ∑ i, (starRingEnd ℂ) (U i₀ i) * V i j = - ∑ i, V j i * x i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hU0, hV i j]; ring
      rw [this, hVx, ← hU1, Complex.conj_conj]
    have e2 : W i₀ q = - ((μ : ℂ) * ∑ j, (starRingEnd ℂ) (U q j) * U i₁ j) := by
      simp only [hW, rot2, e1]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, orth]
    simp only [eq_comm (a := i₁)]
    split_ifs <;> simp
  have row1 : ∀ q, W i₁ q = if q = i₀ then (μ : ℂ) else 0 := by
    intro q
    have e1 : ∀ j, ∑ i, (starRingEnd ℂ) (U i₁ i) * V i j = (μ : ℂ) * U i₀ j := by
      intro j
      have : ∑ i, (starRingEnd ℂ) (U i₁ i) * V i j = - ∑ i, V j i * y i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hU1, hV i j]; ring
      rw [this, hVy, neg_neg, ← hU0, Complex.conj_conj]
    have e2 : W i₁ q = (μ : ℂ) * ∑ j, (starRingEnd ℂ) (U q j) * U i₀ j := by
      simp only [hW, rot2, e1]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, orth]
    simp only [eq_comm (a := i₀)]
    split_ifs <;> simp
  exact ⟨U, μ, hμ, hU, hU', hWa, row0, row1⟩
#print axioms exists_isolated_plane
end YangEvenCuts.Reused

