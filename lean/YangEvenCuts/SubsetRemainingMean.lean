import YangEvenCuts.SubsetCovRows
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

theorem subset_remaining_mean (s:Finset ι) (t:ι→ℝ) (j:ℕ) (hsum:∑ i∈s,t i=1) (he:0<subsetElem s t j):
    1-∑ i∈s,t i*subsetInclusion s t j {i}=(j+1:ℕ)*subsetElem s t (j+1)/subsetElem s t j:=by
  let E:=subsetElem s t j
  have H1 (i:ι) (hi:i∈s):E-subsetMass s t j {i}=subsetElem (s.erase i) t j:=by
    have h:=subsetElemZ_insert (s.erase i) t i (Finset.notMem_erase _ _) (j:ℤ)
    rw [Finset.insert_erase hi,subsetElemZ,ite_eq_left (Int.natCast_nonneg _),Int.toNat_natCast,subsetElemZ,ite_eq_left (Int.natCast_nonneg _),Int.toNat_natCast] at h
    rw [subsetMass_exact s t j {i} (Finset.singleton_subset_iff.mpr hi),Finset.prod_singleton,Finset.card_singleton,Finset.sdiff_singleton_eq_erase]
    push_cast
    change E=_ at h
    linarith
  have H2 (i:ι) (hi:i∈s):t i*subsetElem (s.erase i) t j=subsetMass s t (j+1) {i}:=by
    rw [subsetMass_exact s t (j+1) {i} (Finset.singleton_subset_iff.mpr hi),Finset.prod_singleton,Finset.card_singleton,Finset.sdiff_singleton_eq_erase,
      show ((↑(j+1:ℕ):ℤ)-↑(1:ℕ))=(j:ℤ) by omega,subsetElemZ,ite_eq_left (Int.natCast_nonneg _),Int.toNat_natCast]
  have hsum2:(∑ i∈s,t i*subsetElem (s.erase i) t j)=(j+1:ℕ)*subsetElem s t (j+1):=by
    have hh:(∑ i∈s,t i*subsetElem (s.erase i) t j)=∑ i∈s,subsetMass s t (j+1) {i}:=Finset.sum_congr rfl H2
    rw [hh,show (∑ i∈s,subsetMass s t (j+1) {i})=((j+1:ℕ):ℝ)*subsetMass s t (j+1) ∅ from subsetMass_sum_insert s t (j+1) ∅,subsetMass_empty]
  calc
    _=(∑ i∈s,t i*(1-subsetInclusion s t j {i})):=by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hsum]
    _= (∑ i∈s,t i*subsetElem (s.erase i) t j)/E:=by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      unfold subsetInclusion
      change t i*(1-subsetMass s t j {i}/E)=_
      rw [←H1 i hi]
      field_simp [show E≠0 from he.ne']
    _=_:=by rw [hsum2]

end YangEvenCuts
