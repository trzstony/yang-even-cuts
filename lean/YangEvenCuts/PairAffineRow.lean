import YangEvenCuts.PairAffineSupport
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n m:ℕ}

theorem pairAffine_row_sum {ι κ:Type*} [Fintype ι] [Fintype κ]
    (A:ι→κ→ℂ) (T:κ→Finset ι) (C:ℝ)
    (hC:0≤C) (hzero:∀ j i,i∉T j→A i j=0)
    (hcard:∀ j, (T j).card≤C) :
    ∑ j,‖∑ i,A i j‖^2≤C*∑ i,∑ j,‖A i j‖^2 := by
  rw [Finset.sum_comm (f:=fun i j=>‖A i j‖^2),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hEq:∑ i∈T j,A i j=∑ i,A i j:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; exact hzero j i hi
  rw [←hEq]
  calc
    _ ≤ ((T j).card:ℝ)*∑ i∈T j,‖A i j‖^2:=pairAffine_sum_bound _ _
    _ ≤ C*∑ i,‖A i j‖^2:=by
      apply mul_le_mul (hcard j) _ (Finset.sum_nonneg fun _ _=>sq_nonneg _) hC
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)

theorem pairAffine_lower_row (hm:1≤m) (hmn:m≤n) (b:Fin n→ℝ) (v:Form (2*n) (2*m)) :
    ‖weightedLower b (gradeEmbed v)‖^2≤
    (n-m+1:ℕ)*∑ i:Fin n,b i^2*‖lowerPlane i (gradeEmbed v)‖^2 := by
  classical
  let A (i:Fin n) (S:Finset (Fin (2*n))):ℂ:=(b i:ℂ)*lowerPlane i (gradeEmbed v) S
  let T (S:Finset (Fin (2*n))):Finset (Fin n):=if S.card+2=2*m then vacantPlanes S else ∅
  have hz:∀ S i,i∉T S→A i S=0:=by
    intro S i hi
    by_cases h:S.card+2=2*m
    · have hn:¬(evenCoord i∉S∧oddCoord i∉S):=by simpa [T,h,vacantPlanes] using hi
      simp [A,lowerPlane_vacancy i _ _ hn]
    · simp [A,lowerPlane_support i v S h]
  have hc:∀ S,((T S).card:ℝ)≤(n-m+1:ℕ):=by
    intro S
    by_cases h:S.card+2=2*m
    · have hh:=vacantPlanes_card S
      have hnat:(vacantPlanes S).card≤n-m+1:=by omega
      simpa only [T,if_pos h] using (Nat.cast_le.mpr hnat : ((vacantPlanes S).card:ℝ)≤(n-m+1:ℕ))
    · simp [T,h]; positivity
  have H:=pairAffine_row_sum A T ((n-m+1:ℕ):ℝ) (by positivity) hz hc
  rw [weightedLower,LinearMap.sum_apply,EuclideanSpace.norm_sq_eq]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul]
  change (∑ S,‖∑ i,A i S‖^2)≤_
  apply H.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [A,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←Finset.mul_sum,←EuclideanSpace.norm_sq_eq]

theorem pairAffine_upper_row (b:Fin n→ℝ) (v:Form (2*n) (2*m)) :
    ‖star (weightedLower b) (gradeEmbed v)‖^2≤
    (m+1:ℕ)*∑ i:Fin n,b i^2*‖star (lowerPlane i) (gradeEmbed v)‖^2 := by
  classical
  let A (i:Fin n) (S:Finset (Fin (2*n))):ℂ:=(b i:ℂ)*star (lowerPlane i) (gradeEmbed v) S
  let T (S:Finset (Fin (2*n))):Finset (Fin n):=if S.card=2*m+2 then occupiedPlanes S else ∅
  have hz:∀ S i,i∉T S→A i S=0:=by
    intro S i hi
    by_cases h:S.card=2*m+2
    · have hn:¬(evenCoord i∈S∧oddCoord i∈S):=by simpa [T,h,occupiedPlanes] using hi
      simp [A,upperPlane_occupancy i _ _ hn]
    · simp [A,upperPlane_support i v S h]
  have hc:∀ S,((T S).card:ℝ)≤(m+1:ℕ):=by
    intro S
    by_cases h:S.card=2*m+2
    · have hh:=occupiedPlanes_card S
      have hnat:(occupiedPlanes S).card≤m+1:=by omega
      simpa only [T,if_pos h] using (Nat.cast_le.mpr hnat : ((occupiedPlanes S).card:ℝ)≤(m+1:ℕ))
    · simp [T,h]; positivity
  have H:=pairAffine_row_sum A T ((m+1:ℕ):ℝ) (by positivity) hz hc
  rw [weightedLower_star,LinearMap.sum_apply,EuclideanSpace.norm_sq_eq]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul]
  change (∑ S,‖∑ i,A i S‖^2)≤_
  apply H.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [A,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←Finset.mul_sum,←EuclideanSpace.norm_sq_eq]
end
end YangEvenCuts
