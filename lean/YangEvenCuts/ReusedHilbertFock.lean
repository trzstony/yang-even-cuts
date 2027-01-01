import YangEvenCuts.FockAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
Licensed MIT infrastructure from Damian Gallardo Loya, yang-conjecture,
lean/YangRDM/Defs.lean, CAR.lean and Fock.lean, pinned d466d89e772fe32de65916fec4bd70261febaaca.
Imports and namespace adapted; no external proof certificates or bounds.
The explicit equivalence with our coordinate creators and removals is below.
See THIRD_PARTY/Gallardo-LICENSE.md.
-/
namespace YangEvenCuts.Reused
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

section Abstract
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
/-- Canonical anticommutation relations, instantiated below (not an axiom). -/
structure CAR (a : ι → 𝒜) : Prop where
  anti : ∀ i j, a i * a j + a j * a i = 0
  car : ∀ i j, a i * star (a j) + star (a j) * a i = if i = j then 1 else 0
end Abstract

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
/-- Fock space over the orbitals `ι`: a vector gives an amplitude to every set of occupied orbitals. -/
abbrev Fk (ι : Type*) [Fintype ι] [LinearOrder ι] := EuclideanSpace ℂ (Finset ι)

/-- the sign `(-1)^#{j ∈ S : j < i}` -/
noncomputable def sg (i : ι) (S : Finset ι) : ℂ := (-1) ^ (S.filter (· < i)).card

/-- The annihilator of orbital `i`: `(a_i f)(S) = (-1)^#{j ∈ S : j < i} f(S ∪ {i})` for `i ∉ S`,
and `0` for `i ∈ S`. -/
noncomputable def ann (i : ι) : Fk ι →ₗ[ℂ] Fk ι where
  toFun f := WithLp.toLp 2 fun S => if i ∈ S then 0 else sg i S * f (insert i S)
  map_add' f g := by
    ext S; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' z f := by
    ext S; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring


theorem sg_mul_self (i : ι) (S : Finset ι) : sg i S * sg i S = 1 := by
  unfold sg; rw [← mul_pow]; norm_num

theorem conj_sg (i : ι) (S : Finset ι) : (starRingEnd ℂ) (sg i S) = sg i S := by
  unfold sg; simp

theorem sg_insert {i j : ι} {S : Finset ι} (hj : j ∉ S) :
    sg i (insert j S) = (if j < i then -1 else 1) * sg i S := by
  unfold sg
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]; ring
  · ring

/-- creator of orbital `i` -/
noncomputable def cre (i : ι) : Fk ι →ₗ[ℂ] Fk ι where
  toFun f := WithLp.toLp 2 fun S => if i ∈ S then sg i (S.erase i) * f (S.erase i) else 0
  map_add' f g := by
    ext S; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' z f := by
    ext S; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem ann_apply (i : ι) (f : Fk ι) (S : Finset ι) :
    ann i f S = if i ∈ S then 0 else sg i S * f (insert i S) := rfl

theorem cre_apply (i : ι) (f : Fk ι) (S : Finset ι) :
    cre i f S = if i ∈ S then sg i (S.erase i) * f (S.erase i) else 0 := rfl

theorem star_ann (i : ι) : star (ann i) = (cre i : Fk ι →ₗ[ℂ] Fk ι) := by
  rw [LinearMap.star_eq_adjoint]
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, ann_apply, cre_apply]
  have e1 : ∑ S, y S * (starRingEnd ℂ) (if i ∈ S then sg i (S.erase i) * x (S.erase i) else 0)
      = ∑ S ∈ univ.filter (fun S : Finset ι => i ∈ S), y S * (starRingEnd ℂ) (sg i (S.erase i) * x (S.erase i)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have e2 : ∑ S, (if i ∈ S then 0 else sg i S * y (insert i S)) * (starRingEnd ℂ) (x S)
      = ∑ S ∈ univ.filter (fun S : Finset ι => i ∉ S), (sg i S * y (insert i S)) * (starRingEnd ℂ) (x S) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [e1, e2]
  refine Finset.sum_nbij' (fun S => S.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro S _; simp
  · intro S hS; exact Finset.insert_erase (by simpa using hS)
  · intro S hS; exact Finset.erase_insert (by simpa using hS)
  · intro S hS
    have : insert i (S.erase i) = S := Finset.insert_erase (by simpa using hS)
    simp only [this, map_mul, conj_sg]; ring

theorem ann_ann (i j : ι) (f : Fk ι) (S : Finset ι) :
    ann i (ann j f) S = if i ∈ S ∨ j ∈ insert i S then 0
      else sg i S * (sg j (insert i S) * f (insert j (insert i S))) := by
  rw [ann_apply, ann_apply]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ insert i S <;> simp [h1, h2]

theorem car_ann : CAR (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) where
  anti i j := by
    ext f S
    simp only [LinearMap.add_apply, mul_apply_eq_comp, PiLp.add_apply, ann_ann, LinearMap.zero_apply,
      PiLp.zero_apply]
    by_cases hij : i = j
    · subst hij; simp
    by_cases h1 : i ∈ S
    · simp [h1]
    by_cases h2 : j ∈ S
    · simp [h2]
    have h3 : j ∉ insert i S := by simp [h2, Ne.symm hij]
    have h4 : i ∉ insert j S := by simp [h1, hij]
    rw [ite_eq_right (by simp [h1, h3]), ite_eq_right (by simp [h2, h4]), sg_insert h1, sg_insert h2,
      Finset.insert_comm i j]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; ring
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; ring
  car i j := by
    rw [star_ann]
    ext f S
    simp only [LinearMap.add_apply, mul_apply_eq_comp, PiLp.add_apply, ann_apply, cre_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i ∈ S
      · simp only [h1, ite_true, Finset.notMem_erase, ite_false, Finset.insert_erase h1, one_apply_eq_self]
        rw [zero_add, ← mul_assoc, sg_mul_self, one_mul]
      · simp only [h1, ite_true, ite_false, Finset.mem_insert_self, Finset.erase_insert h1, one_apply_eq_self]
        rw [add_zero, ← mul_assoc, sg_mul_self, one_mul]
    · simp only [hij, ite_false, LinearMap.zero_apply, PiLp.zero_apply]
      by_cases h1 : i ∈ S
      · have : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, h1⟩
        simp [h1, this]
      by_cases h2 : j ∈ S
      · have h3 : i ∉ S.erase j := fun h => h1 (Finset.mem_of_mem_erase h)
        have h4 : j ∉ S.erase j := Finset.notMem_erase j S
        have h5 : j ∈ insert i S := Finset.mem_insert_of_mem h2
        have h6 : (insert i S).erase j = insert i (S.erase j) := by
          rw [Finset.erase_insert_of_ne hij]
        simp only [h1, h2, h3, h5, ite_true, ite_false, h6]
        have h7 : sg i S = (if j < i then -1 else 1) * sg i (S.erase j) := by
          conv_lhs => rw [← Finset.insert_erase h2]
          exact sg_insert h4
        rw [h7, sg_insert h3]
        rcases lt_or_gt_of_ne hij with h | h
        · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; ring
        · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; ring
      · have h5 : j ∉ insert i S := by simp [h2, Ne.symm hij]
        simp [h2, h5]


end YangEvenCuts.Reused

namespace YangEvenCuts

/-- Exact coefficient bridge to the borrowed EuclideanSpace annihilator. -/
theorem reused_ann_eq_removal {d : ℕ} (a : Fin d) (f : Reused.Fk (Fin d))
    (S : Finset (Fin d)) :
    Reused.ann a f S = removal a (fun T => f T) S := rfl

theorem reused_cre_eq_creation {d : ℕ} (a : Fin d) (f : Reused.Fk (Fin d))
    (S : Finset (Fin d)) :
    Reused.cre a f S = creation a (fun T => f T) S := by
  rw [Reused.cre_apply]
  unfold creation
  have e : Reused.sg a (S.erase a) = occSign a S := occSign_erase_self a S
  rw [e]

theorem reused_inner_eq_fockInner {d : ℕ} (f g : Reused.Fk (Fin d)) :
    Inner.inner ℂ f g = fockInner (fun S => f S) (fun S => g S) := by
  rw [PiLp.inner_apply]
  unfold fockInner
  apply Finset.sum_congr rfl
  intro S _
  rw [RCLike.inner_apply,mul_comm]
  rfl
#print axioms Reused.car_ann
#print axioms Reused.star_ann
#print axioms reused_ann_eq_removal
#print axioms reused_cre_eq_creation
#print axioms reused_inner_eq_fockInner
end YangEvenCuts

