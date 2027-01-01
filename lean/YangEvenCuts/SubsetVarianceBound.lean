import YangEvenCuts.SubsetVariance
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

noncomputable def subsetOffCov (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i h:ι):ℝ:=
  if i=h then 0 else -subsetCov s t j i h

theorem subsetOffCov_nonneg (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i h:ι) (hi:i∈s) (hh:h∈s)
    (he:0<subsetElem s t j) (ht:∀ k∈s,0≤t k):0 ≤ subsetOffCov s t j i h:=by
  unfold subsetOffCov
  split_ifs with heq
  · exact le_rfl
  · exact neg_nonneg.mpr (subsetInclusion_covariance s t j i h hi hh heq he ht).2.2

theorem subsetOffCov_symm (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i h:ι):
    subsetOffCov s t j i h=subsetOffCov s t j h i:=by
  unfold subsetOffCov
  by_cases h:i=h
  · subst i; simp
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),subsetCov_symm]

theorem subsetOffCov_rows (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i:ι) (hi:i∈s) (he:0<subsetElem s t j):
    ∑ h∈s,subsetOffCov s t j i h=subsetCov s t j i i:=by
  have H:=Finset.sum_erase_add s (fun h=>subsetCov s t j i h) hi
  rw [subsetCov_row_zero s t j i he] at H
  rw [←Finset.sum_erase_add s (fun h=>subsetOffCov s t j i h) hi]
  have hdiag:subsetOffCov s t j i i=0:=by simp [subsetOffCov]
  have hsum:(∑ h∈s.erase i,subsetOffCov s t j i h)=∑ h∈s.erase i,-subsetCov s t j i h:=by
    apply Finset.sum_congr rfl
    intro h hh
    rw [subsetOffCov,ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hh))]
  rw [hdiag,add_zero,hsum,Finset.sum_neg_distrib]
  linarith

theorem subsetLinearVariance_bound (s:Finset ι) (t z:ι→ℝ) (j:ℕ)
    (he:0<subsetElem s t j) (ht:∀ k∈s,0≤t k):
    subsetLinearVariance s t z j≤2*∑ i∈s,subsetInclusion s t j {i}*(1-subsetInclusion s t j {i})*(z i)^2:=by
  rw [subsetLinearVariance_pair s t z j he]
  have hE:(-(1/2:ℝ))*(∑ i∈s,∑ h∈s,subsetCov s t j i h*(z i-z h)^2)=
      (1/2:ℝ)*(∑ i∈s,∑ h∈s,subsetOffCov s t j i h*(z i-z h)^2):=by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    unfold subsetOffCov
    by_cases h:i=h
    · subst h; simp
    · rw [ite_eq_right h]; ring
  rw [hE]
  have hbound:(∑ i∈s,∑ h∈s,subsetOffCov s t j i h*(z i-z h)^2)≤
      ∑ i∈s,∑ h∈s,subsetOffCov s t j i h*(2*(z i)^2+2*(z h)^2):=by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro h hh
    apply mul_le_mul_of_nonneg_left _ (subsetOffCov_nonneg s t j i h hi hh he ht)
    nlinarith [sq_nonneg (z i+z h)]
  have hsum:(∑ i∈s,∑ h∈s,subsetOffCov s t j i h*(2*(z i)^2+2*(z h)^2))=
      4*(∑ i∈s,subsetCov s t j i i*(z i)^2):=by
    have hh (i h:ι):subsetOffCov s t j i h*(2*(z i)^2+2*(z h)^2)=
      (2*(z i)^2)*subsetOffCov s t j i h+(2*(z h)^2)*subsetOffCov s t j i h:=by ring
    simp_rw [hh,Finset.sum_add_distrib]
    have H1:(∑ i∈s,∑ h∈s,2*(z i)^2*subsetOffCov s t j i h)=2*(∑ i∈s,subsetCov s t j i i*(z i)^2):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.mul_sum,subsetOffCov_rows s t j i hi he]
      ring
    have H2:(∑ i∈s,∑ h∈s,2*(z h)^2*subsetOffCov s t j i h)=2*(∑ i∈s,subsetCov s t j i i*(z i)^2):=by
      rw [Finset.sum_comm]
      rw [←H1]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro h hh
      rw [subsetOffCov_symm s t j h i]
    rw [H1,H2]
    ring
  rw [hsum] at hbound
  simp_rw [subsetCov_diagonal] at hbound
  linarith only [hbound]

end YangEvenCuts
