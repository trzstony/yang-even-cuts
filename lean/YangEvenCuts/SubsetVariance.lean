import YangEvenCuts.SubsetCovRows
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

noncomputable def subsetLaw (s:Finset ι) (t:ι→ℝ) (j:ℕ) (I:Finset ι):ℝ:=
  (∏ i∈I,t i)/subsetElem s t j

theorem subsetLaw_sum (s:Finset ι) (t:ι→ℝ) (j:ℕ) (he:0<subsetElem s t j):
    ∑ I∈s.powersetCard j,subsetLaw s t j I=1:=by
  unfold subsetLaw
  rw [←Finset.sum_div]
  exact div_self he.ne'

theorem subsetLaw_include (s:Finset ι) (t:ι→ℝ) (j:ℕ) (K:Finset ι):
    ∑ I∈s.powersetCard j,(if K⊆I then subsetLaw s t j I else 0)=subsetInclusion s t j K:=by
  unfold subsetLaw subsetInclusion subsetMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro I hI
  split_ifs <;> simp

noncomputable def subsetLinearSample (s:Finset ι) (z:ι→ℝ) (I:Finset ι):ℝ:=
  ∑ i∈s,if i∈I then z i else 0

theorem subsetLinear_mean (s:Finset ι) (t z:ι→ℝ) (j:ℕ):
    ∑ I∈s.powersetCard j,subsetLaw s t j I*subsetLinearSample s z I=
      ∑ i∈s,z i*subsetInclusion s t j {i}:=by
  unfold subsetLinearSample
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←subsetLaw_include,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases he:i∈I <;> simp [he,Finset.singleton_subset_iff,mul_comm]

theorem subsetLinear_second (s:Finset ι) (t z:ι→ℝ) (j:ℕ):
    ∑ I∈s.powersetCard j,subsetLaw s t j I*(subsetLinearSample s z I)^2=
      ∑ i∈s,∑ h∈s,z i*z h*subsetInclusion s t j {i,h}:=by
  unfold subsetLinearSample
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [←subsetLaw_include,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases h1:i∈I <;> by_cases h2:h∈I <;>
    simp [h1,h2,Finset.insert_subset_iff,Finset.singleton_subset_iff] <;> ring

noncomputable def subsetLinearVariance (s:Finset ι) (t z:ι→ℝ) (j:ℕ):ℝ:=
  let μ:=∑ i∈s,z i*subsetInclusion s t j {i}
  ∑ I∈s.powersetCard j,subsetLaw s t j I*((subsetLinearSample s z I)-μ)^2

theorem subsetLinearVariance_cov (s:Finset ι) (t z:ι→ℝ) (j:ℕ) (he:0<subsetElem s t j):
    subsetLinearVariance s t z j=∑ i∈s,∑ h∈s,subsetCov s t j i h*z i*z h:=by
  let μ:=∑ i∈s,z i*subsetInclusion s t j {i}
  change (∑ I∈s.powersetCard j,subsetLaw s t j I*(subsetLinearSample s z I-μ)^2)=_
  have heq (I:Finset ι):subsetLaw s t j I*(subsetLinearSample s z I-μ)^2=
      subsetLaw s t j I*subsetLinearSample s z I^2-2*μ*(subsetLaw s t j I*subsetLinearSample s z I)+μ^2*subsetLaw s t j I:=by ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,subsetLinear_second,subsetLinear_mean,subsetLaw_sum s t j he]
  change (∑ i∈s,∑ h∈s,z i*z h*subsetInclusion s t j {i,h})-2*μ*μ+μ^2*1=_
  have H:μ^2=∑ i∈s,∑ h∈s,z i*z h*(subsetInclusion s t j {i}*subsetInclusion s t j {h}):=by
    unfold μ
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    ring
  calc
    _=(∑ i∈s,∑ h∈s,z i*z h*subsetInclusion s t j {i,h})-μ^2:=by ring
    _=_:=by
      rw [H,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h hh
      unfold subsetCov
      ring

theorem subsetLinearVariance_pair (s:Finset ι) (t z:ι→ℝ) (j:ℕ) (he:0<subsetElem s t j):
    subsetLinearVariance s t z j= -(1/2:ℝ)*(∑ i∈s,∑ h∈s,subsetCov s t j i h*(z i-z h)^2):=by
  rw [subsetLinearVariance_cov s t z j he]
  have heq (i h:ι):subsetCov s t j i h*(z i-z h)^2=
      z i^2*subsetCov s t j i h-2*(subsetCov s t j i h*z i*z h)+z h^2*subsetCov s t j i h:=by ring
  have H1:(∑ i∈s,∑ h∈s,z i^2*subsetCov s t j i h)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [←Finset.mul_sum,subsetCov_row_zero s t j i he,mul_zero]
  have H2:(∑ i∈s,∑ h∈s,z h^2*subsetCov s t j i h)=0:=by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro h hh
    have he':(∑ i∈s,z h^2*subsetCov s t j i h)=∑ i∈s,z h^2*subsetCov s t j h i:=Finset.sum_congr rfl (fun i _=>by rw [subsetCov_symm s t j i h])
    rw [he',←Finset.mul_sum,subsetCov_row_zero s t j h he,mul_zero]
  simp_rw [heq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [H2]
  simp only [subsetCov_row_zero s t j _ he,mul_zero,Finset.sum_const_zero,zero_sub,add_zero]
  ring

end YangEvenCuts
