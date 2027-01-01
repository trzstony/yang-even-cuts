import YangEvenCuts.RigidityWeightedLoss
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def rigidityTail (L:ℕ) (x:PlaneFock n):PlaneFock n:=
  WithLp.toLp 2 (fun S=>if 2*L<(subsetSingles S).card then x S else 0)

theorem rigidityTail_apply (L:ℕ) (x:PlaneFock n) (S:Finset (Fin (2*n))):
    rigidityTail L x S=if 2*L<(subsetSingles S).card then x S else 0:=rfl

theorem rigidityTail_grade (p L:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    sectorGradeSupport p (rigidityTail L x):=by
  intro S hS
  rw [rigidityTail_apply] at hS
  split_ifs at hS
  · exact hx S hS
  · exact False.elim (hS rfl)

theorem rigidityTail_sum (p m L:ℕ) (hm:p<m) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    rigidityTail L x=∑ j∈(Finset.range m).filter (fun j=>L<j),rigidityIndex j x:=by
  classical
  ext S
  simp only [WithLp.ofLp_sum,Finset.sum_apply,rigidityIndex_apply,rigidityTail_apply]
  by_cases h:x S=0
  · simp [h]
  obtain ⟨j,hj,hj'⟩:=rigidityIndex_exists p x hx S h
  by_cases hL:L<j
  · rw [if_pos (by omega),Finset.sum_eq_single j]
    · rw [if_pos hj']
    · intro i hi hne
      rw [if_neg (by omega)]
    · intro H
      exact False.elim (H (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hL⟩))
  · rw [if_neg (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hi':= (Finset.mem_filter.mp hi).2
    rw [if_neg (by omega)]

theorem rigidityTail_norm (p m L:ℕ) (hm:p<m) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    ‖rigidityTail L x‖^2=∑ j∈(Finset.range m).filter (fun j=>L<j),‖rigidityIndex j x‖^2:=by
  classical
  simp only [EuclideanSpace.norm_sq_eq,rigidityIndex_apply,rigidityTail_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases h:x S=0
  · simp [h]
  obtain ⟨j,hj,hj'⟩:=rigidityIndex_exists p x hx S h
  by_cases hL:L<j
  · rw [if_pos (by omega),Finset.sum_eq_single j]
    · rw [if_pos hj']
    · intro i hi hne
      rw [if_neg (by omega),norm_zero,zero_pow (by decide)]
    · intro H
      exact False.elim (H (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hL⟩))
  · rw [if_neg (by omega),norm_zero,zero_pow (by decide)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hi':= (Finset.mem_filter.mp hi).2
    rw [if_neg (by omega),norm_zero,zero_pow (by decide)]

theorem rigidityTail_weight (p m L:ℕ) (hm:p<m) (lam:ℝ) (hlam:0≤lam)
    (x:PlaneFock n) (hx:sectorGradeSupport p x):
    min 1 (lam*(L:ℝ))*‖rigidityTail L x‖^2≤
      ∑ j∈Finset.range m,min 1 (lam*(j:ℝ))*‖rigidityIndex j x‖^2:=by
  rw [rigidityTail_norm p m L hm x hx,Finset.mul_sum]
  calc
    _≤∑ j∈(Finset.range m).filter (fun j=>L<j),min 1 (lam*(j:ℝ))*‖rigidityIndex j x‖^2:=by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact min_le_min_left _ (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_filter.mp hj).2.le) hlam)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj hnot=>by positivity)

end YangEvenCuts
