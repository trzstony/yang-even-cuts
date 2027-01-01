import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Coordinate model and scalar normalizations for Zhao–Yu, v2, §1.
This file does not assert any of the undischarged Yang upper bounds.
-/

open scoped BigOperators

namespace YangEvenCuts

/-- The paper's real-valued squared paired constant. -/
noncomputable def yang (r s t : ℕ) : ℝ :=
  ((r+s).factorial : ℝ) * ((s+t).factorial : ℝ) * ((t+r).factorial : ℝ) /
  ((r.factorial : ℝ) * (s.factorial : ℝ) * (t.factorial : ℝ) *
    ((r+s+t).factorial : ℝ))

theorem yang_pos (r s t : ℕ) : 0 < yang r s t := by
  unfold yang
  positivity

theorem yang_swap₁₂ (r s t : ℕ) : yang r s t = yang s r t := by
  unfold yang
  rw [show s+r = r+s by omega, show t+s = s+t by omega,
    show r+t = t+r by omega]
  congr 1 <;> ring

theorem yang_swap₂₃ (r s t : ℕ) : yang r s t = yang r t s := by
  unfold yang
  rw [show r+t = t+r by omega, show t+s = s+t by omega,
    show s+r = r+s by omega, show t+r+s = r+s+t by omega]
  congr 1 <;> ring

theorem yang_zero (s t : ℕ) : yang 0 s t = 1 := by
  unfold yang
  simp only [Nat.zero_add, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  have hs : (s.factorial : ℝ) ≠ 0 := by positivity
  have ht : (t.factorial : ℝ) ≠ 0 := by positivity
  have hst : ((s+t).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- Orthonormal determinant-coordinate index set. -/
abbrev DetIndex (d k : ℕ) := {I : Finset (Fin d) // I.card = k}

/-- Coefficients of a degree-k complex alternating form in increasing wedges. -/
abbrev Form (d k : ℕ) := DetIndex d k → ℂ

/-- Squared Hilbert norm; not the supremum norm of a function space. -/
noncomputable def normSq {d k : ℕ} (x : Form d k) : ℝ :=
  ∑ I, ‖x I‖ ^ 2

/-- Inner product linear in its second slot, as in the paper. -/
noncomputable def inner {d k : ℕ} (x y : Form d k) : ℂ :=
  ∑ I, (star (x I)) * y I

theorem normSq_nonneg {d k : ℕ} (x : Form d k) : 0 ≤ normSq x := by
  unfold normSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Signed shuffle of concatenated increasing determinant lists. -/
def shuffleSign {d : ℕ} (I J : Finset (Fin d)) : ℂ :=
  (-1 : ℂ) ^ ((I.product J).filter (fun ij => ij.2 < ij.1)).card

/-- Exterior multiplication in determinant coordinates. Overlapping lists
give zero; disjoint lists concatenate with the inversion sign. -/
noncomputable def wedge {d k l : ℕ} (x : Form d k) (y : Form d l) : Form d (k+l) :=
  fun K => ∑ I : DetIndex d k, ∑ J : DetIndex d l,
    if Disjoint I.val J.val ∧ I.val ∪ J.val = K.val then
      shuffleSign I.val J.val * x I * y J
    else 0

/-- Pair-plane coordinate coefficients; a k-plane set indexes the wedge
of its 2k coordinates. The embedding into the full Form is a separate obligation. -/
abbrev PairedForm (n j : ℕ) := DetIndex n j → ℂ

noncomputable def flatPaired (n j : ℕ) : PairedForm n j :=
  fun _ => ((Real.sqrt (n.choose j : ℝ))⁻¹ : ℝ)

theorem detIndex_card (d k : ℕ) : Fintype.card (DetIndex d k) = d.choose k := by
  classical
  let e : DetIndex d k ≃ {I // I ∈ (Finset.univ : Finset (Fin d)).powersetCard k} :=
    { toFun := fun I => ⟨I.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.property⟩⟩
      invFun := fun I => ⟨I.val, (Finset.mem_powersetCard.mp I.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa [Finset.card_powersetCard] using Fintype.card_congr e

/-- Flat paired coefficients have squared Hilbert norm one, including j=0. -/
theorem flatPaired_unit {n j : ℕ} (hj : j ≤ n) :
    normSq (flatPaired n j) = 1 := by
  have hc : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hs : Real.sqrt (n.choose j : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hc)
  simp only [normSq, flatPaired, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), Finset.sum_const,
    Finset.card_univ, detIndex_card, nsmul_eq_mul]
  rw [inv_pow, Real.sq_sqrt hc.le]
  field_simp

end YangEvenCuts
