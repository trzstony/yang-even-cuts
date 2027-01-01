import YangEvenCuts.SubsetVarianceBound
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

theorem subsetLinearVariance_translate (s:Finset ι) (t z:ι→ℝ) (j:ℕ) (a:ℝ)
    (he:0<subsetElem s t j):
    subsetLinearVariance s t z j=subsetLinearVariance s t (fun i=>z i-a) j:=by
  unfold subsetLinearVariance
  have hm:(∑ i∈s,(z i-a)*subsetInclusion s t j {i})=
      (∑ i∈s,z i*subsetInclusion s t j {i})-a*(j:ℝ):=by
    simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,subsetInclusion_sum s t j he]
  rw [hm]
  apply Finset.sum_congr rfl
  intro I hI
  have hIs:= (Finset.mem_powersetCard.mp hI).1
  have hIc:= (Finset.mem_powersetCard.mp hI).2
  have hs (f:ι→ℝ):subsetLinearSample s f I=∑ i∈I,f i:=by
    unfold subsetLinearSample
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hIs]
  rw [hs,hs,Finset.sum_sub_distrib,Finset.sum_const,hIc,nsmul_eq_mul]
  ring

theorem subsetLinearVariance_center_bound (s:Finset ι) (t z:ι→ℝ) (j:ℕ) (a:ℝ)
    (he:0<subsetElem s t j) (ht:∀ i∈s,0≤t i):
    subsetLinearVariance s t z j≤2*∑ i∈s,(z i-a)^2:=by
  rw [subsetLinearVariance_translate s t z j a he]
  apply (subsetLinearVariance_bound s t (fun i=>z i-a) j he ht).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h0,h1⟩:=subsetInclusion_bounds s t j {i} he ht
  have H:subsetInclusion s t j {i}*(1-subsetInclusion s t j {i})≤1:=
    (mul_le_of_le_one_right h0 (by linarith)).trans h1
  exact mul_le_of_le_one_left (sq_nonneg _) H

end YangEvenCuts
