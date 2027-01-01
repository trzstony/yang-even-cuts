import YangEvenCuts.SubsetVarianceBound
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

noncomputable def subsetComplexVariance (s:Finset ι) (t:ι→ℝ) (z:ι→ℂ) (j:ℕ):ℝ:=
  let μ:=∑ i∈s,(subsetInclusion s t j {i}:ℂ)*z i
  ∑ I∈s.powersetCard j,subsetLaw s t j I*‖(∑ i∈s,if i∈I then z i else 0)-μ‖^2

theorem subsetComplexVariance_split (s:Finset ι) (t:ι→ℝ) (z:ι→ℂ) (j:ℕ):
    subsetComplexVariance s t z j=subsetLinearVariance s t (fun i=>(z i).re) j+
      subsetLinearVariance s t (fun i=>(z i).im) j:=by
  unfold subsetComplexVariance subsetLinearVariance
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero,subsetLinearSample]
  have hr:(∑ i∈s,(if i∈I then z i else 0).re)=∑ i∈s,if i∈I then (z i).re else 0:=by
    apply Finset.sum_congr rfl; intro i hi; split_ifs <;> simp
  have hm:(∑ i∈s,(if i∈I then z i else 0).im)=∑ i∈s,if i∈I then (z i).im else 0:=by
    apply Finset.sum_congr rfl; intro i hi; split_ifs <;> simp
  rw [hr,hm]
  simp_rw [mul_comm (subsetInclusion s t j _)]
  ring

theorem subsetComplexVariance_bound (s:Finset ι) (t:ι→ℝ) (z:ι→ℂ) (j:ℕ)
    (he:0<subsetElem s t j) (ht:∀ i∈s,0≤t i):
    subsetComplexVariance s t z j≤2*∑ i∈s,subsetInclusion s t j {i}*(1-subsetInclusion s t j {i})*‖z i‖^2:=by
  rw [subsetComplexVariance_split]
  apply (add_le_add (subsetLinearVariance_bound s t (fun i=>(z i).re) j he ht)
    (subsetLinearVariance_bound s t (fun i=>(z i).im) j he ht)).trans
  rw [←mul_add,←Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring_nf
  exact le_rfl

end YangEvenCuts
