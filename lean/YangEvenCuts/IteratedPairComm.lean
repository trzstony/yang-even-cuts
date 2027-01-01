import YangEvenCuts.PairCommutatorNorm
import Mathlib.Tactic.NoncommRing

/-! The exact iterated commutators used in §4.  Distinct pair planes
commute; within a plane the three operators close under commutation. -/
namespace YangEvenCuts
open scoped BigOperators

def opComm {R : Type*} [Ring R] (X Y : R) : R := X*Y-Y*X

noncomputable def planeJ {n : ℕ} (i : Fin n) : FockOp n :=
  opComm (lowerPlane i) (star (lowerPlane i))

theorem opComm_add_right {R : Type*} [Ring R] (X Y Z : R) :
    opComm X (Y+Z) = opComm X Y + opComm X Z := by
  unfold opComm
  noncomm_ring

theorem opComm_product_right {R : Type*} [Ring R] (X Y Z : R) :
    opComm X (Y*Z) = opComm X Y * Z + Y * opComm X Z := by
  unfold opComm
  noncomm_ring

theorem opComm_antisymm {R : Type*} [Ring R] (X Y : R) :
    opComm X Y = -opComm Y X := by unfold opComm; abel

theorem ann_anti {n : ℕ} (i j : Fin (2*n)) :
    (Reused.ann i : FockOp n) * Reused.ann j =
      -(Reused.ann j * Reused.ann i) := by
  have h := (Reused.car_ann (ι := Fin (2*n))).anti i j
  exact eq_neg_of_add_eq_zero_left h

theorem ann_sq_zero {n : ℕ} (i : Fin (2*n)) :
    (Reused.ann i : FockOp n) * Reused.ann i = 0 := by
  ext f S
  simp only [mul_apply_eq_comp, reused_ann_eq_removal, LinearMap.zero_apply, PiLp.zero_apply]
  exact congrFun (removal_nilpotent i (fun S => f S)) S

theorem lowerPlane_sq_zero {n : ℕ} (i : Fin n) :
    lowerPlane i * lowerPlane i = 0 := by
  unfold lowerPlane
  rw [show (Reused.ann (oddCoord i) * Reused.ann (evenCoord i)) *
      (Reused.ann (oddCoord i) * Reused.ann (evenCoord i)) =
      Reused.ann (oddCoord i) * (Reused.ann (evenCoord i) * Reused.ann (oddCoord i)) *
        Reused.ann (evenCoord i) by noncomm_ring]
  rw [ann_anti (evenCoord i) (oddCoord i)]
  simp [← mul_assoc,ann_sq_zero]

theorem lowerPlane_star_sq_zero {n : ℕ} (i : Fin n) :
    star (lowerPlane i) * star (lowerPlane i) = 0 := by
  simpa only [star_mul,star_zero] using congrArg star (lowerPlane_sq_zero i)

theorem lowerPlanes_commute {n : ℕ} (i j : Fin n) :
    lowerPlane i * lowerPlane j = lowerPlane j * lowerPlane i := by
  unfold lowerPlane
  exact even_pair_commute _ _ _ _ (ann_anti _ _) (ann_anti _ _) (ann_anti _ _) (ann_anti _ _)

theorem upperPlanes_commute {n : ℕ} (i j : Fin n) :
    star (lowerPlane i) * star (lowerPlane j) = star (lowerPlane j) * star (lowerPlane i) := by
  simpa only [star_mul] using congrArg star (lowerPlanes_commute j i)

theorem planeJ_apply {n : ℕ} (i : Fin n) (f : PlaneFock n) (S : Finset (Fin (2*n))) :
    planeJ i f S = planeDiagonal i S * f S :=
  pair_diagonal_apply i f S

theorem planeJ_contraction {n : ℕ} (i : Fin n) (f : PlaneFock n) :
    ‖planeJ i f‖ ≤ ‖f‖ := by
  have h : ‖planeJ i f‖^2 ≤ ‖f‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro S _
    rw [planeJ_apply,norm_mul]
    have hh := mul_le_mul_of_nonneg_right (planeDiagonal_norm_le i S) (norm_nonneg (f S))
    rw [one_mul] at hh
    exact pow_le_pow_left₀ (by positivity) hh 2
  exact le_of_sq_le_sq h (norm_nonneg _)

-- Single-mode norm estimate from CAR, with no appeal to a norm of the dimension.
theorem ann_contractions {n : ℕ} (i : Fin (2*n)) (f : PlaneFock n) :
    ‖(Reused.ann i : FockOp n) f‖^2 + ‖(star (Reused.ann i : FockOp n)) f‖^2 = ‖f‖^2 := by
  let a : FockOp n := Reused.ann i
  have h : a * star a + star a * a = 1 := by
    simpa [a] using (Reused.car_ann (ι := Fin (2*n))).car i i
  have h₁ : (Inner.inner ℂ (a f) (a f)) = Inner.inner ℂ f ((star a * a) f) := by
    rw [mul_apply_eq_comp, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
  have h₂ : (Inner.inner ℂ (star a f) (star a f)) = Inner.inner ℂ f ((a * star a) f) := by
    have hh := LinearMap.adjoint_inner_right (star a) f (star a f)
    simpa only [← LinearMap.star_eq_adjoint, star_star, mul_apply_eq_comp] using hh.symm
  have h₃ : Inner.inner ℂ (a f) (a f) + Inner.inner ℂ (star a f) (star a f) =
      Inner.inner ℂ f f := by
    rw [h₁,h₂, ← inner_add_right, ← LinearMap.add_apply, add_comm (star a * a), h, one_apply_eq_self]
  have hh := congrArg Complex.re h₃
  have hre (v : PlaneFock n) : (Inner.inner ℂ v v).re = ‖v‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) v
  simpa only [Complex.add_re, hre, a] using hh

theorem ann_contraction {n : ℕ} (i : Fin (2*n)) (f : PlaneFock n) :
    ‖(Reused.ann i : FockOp n) f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [ann_contractions i f, sq_nonneg ‖(star (Reused.ann i : FockOp n)) f‖]

theorem cre_contraction {n : ℕ} (i : Fin (2*n)) (f : PlaneFock n) :
    ‖(star (Reused.ann i : FockOp n)) f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [ann_contractions i f, sq_nonneg ‖(Reused.ann i : FockOp n) f‖]

theorem lowerPlane_contraction {n : ℕ} (i : Fin n) (f : PlaneFock n) :
    ‖lowerPlane i f‖ ≤ ‖f‖ := by
  rw [lowerPlane,mul_apply_eq_comp]
  exact (ann_contraction _ _).trans (ann_contraction _ _)

theorem upperPlane_contraction {n : ℕ} (i : Fin n) (f : PlaneFock n) :
    ‖(star (lowerPlane i)) f‖ ≤ ‖f‖ := by
  rw [lowerPlane,star_mul,mul_apply_eq_comp]
  exact (cre_contraction _ _).trans (cre_contraction _ _)

-- One-plane sl₂ commutators, independently established using occupation coordinates.
theorem lower_J_same {n : ℕ} (i : Fin n) :
    opComm (lowerPlane i) (planeJ i) = (-2 : ℂ) • lowerPlane i := by
  ext f S
  rw [opComm, LinearMap.sub_apply, PiLp.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    planeJ_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [lowerPlane_apply, lowerPlane_apply]
  unfold pairRemoval removal planeDiagonal
  by_cases he : evenCoord i ∈ S <;> by_cases ho : oddCoord i ∈ S <;>
    simp [he,ho,even_ne_odd i i]
  rw [show ((planeJ i) f).ofLp (insert (evenCoord i) (insert (oddCoord i) S)) =
      planeDiagonal i (insert (evenCoord i) (insert (oddCoord i) S)) *
        f (insert (evenCoord i) (insert (oddCoord i) S)) from planeJ_apply i f _]
  simp [planeDiagonal]
  ring

theorem upper_J_same {n : ℕ} (i : Fin n) :
    opComm (star (lowerPlane i)) (planeJ i) = (2 : ℂ) • star (lowerPlane i) := by
  have hJ : star (planeJ i) = planeJ i := by simp [planeJ,opComm,star_sub,star_mul]
  have h := congrArg star (lower_J_same i)
  simp only [opComm,star_sub,star_mul,hJ,star_smul] at h
  have h' : planeJ i * star (lowerPlane i) - star (lowerPlane i) * planeJ i =
      (-2 : ℂ) • star (lowerPlane i) := by simpa using h
  rw [opComm, ← neg_sub, h']
  simp

theorem lower_J_cross {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    opComm (lowerPlane i) (planeJ j) = 0 := by
  have h₁ : opComm (lowerPlane i) (lowerPlane j) = 0 := by
    unfold opComm; rw [lowerPlanes_commute i j,sub_self]
  have h₂ : opComm (lowerPlane i) (star (lowerPlane j)) = 0 := by
    unfold opComm; rw [crossPlane_commute i j hij,sub_self]
  unfold planeJ
  rw [show opComm (lowerPlane i) (opComm (lowerPlane j) (star (lowerPlane j))) =
      opComm (lowerPlane i) (lowerPlane j * star (lowerPlane j)) -
        opComm (lowerPlane i) (star (lowerPlane j) * lowerPlane j) by
    unfold opComm; noncomm_ring]
  simp [opComm_product_right,h₁,h₂]

theorem upper_J_cross {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    opComm (star (lowerPlane i)) (planeJ j) = 0 := by
  have hJ : star (planeJ j) = planeJ j := by simp [planeJ,opComm,star_sub,star_mul]
  have h := congrArg star (lower_J_cross i j hij)
  simp only [opComm,star_sub,star_mul,hJ,star_zero] at h
  rw [opComm,← neg_sub,h,neg_zero]

#print axioms lower_J_same
#print axioms upper_J_same
#print axioms lower_J_cross
#print axioms upper_J_cross
#print axioms lowerPlane_contraction
end YangEvenCuts
