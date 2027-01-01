import YangEvenCuts.SubsetInclusion
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

theorem subsetMass_empty (s:Finset ι) (t:ι→ℝ) (j:ℕ):subsetMass s t j ∅=subsetElem s t j:=by
  simp [subsetMass,subsetElem]

theorem subsetMass_sum_insert (s:Finset ι) (t:ι→ℝ) (j:ℕ) (K:Finset ι):
    (∑ i∈s,subsetMass s t j (insert i K))=(j:ℝ)*subsetMass s t j K:=by
  unfold subsetMass
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hIs:= (Finset.mem_powersetCard.mp hI).1
  have hIc:= (Finset.mem_powersetCard.mp hI).2
  by_cases hK:K⊆I
  · rw [ite_eq_left hK]
    have he:(∑ i∈s,(if insert i K⊆I then ∏ k∈I,t k else 0))=∑ i∈s,if i∈I then ∏ k∈I,t k else 0:=by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.insert_subset_iff,hK,and_true]
    rw [he,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hIs,Finset.sum_const,hIc,nsmul_eq_mul]
  · rw [ite_eq_right hK,mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    rw [ite_eq_right (fun H=>hK (Finset.insert_subset_iff.mp H).2)]

theorem subsetInclusion_sum (s:Finset ι) (t:ι→ℝ) (j:ℕ) (he:0<subsetElem s t j):
    ∑ i∈s,subsetInclusion s t j {i}=(j:ℝ):=by
  unfold subsetInclusion
  rw [←Finset.sum_div,show (∑ i∈s,subsetMass s t j {i})=(j:ℝ)*subsetMass s t j ∅ from subsetMass_sum_insert s t j ∅,
    subsetMass_empty,mul_div_cancel_right₀ _ he.ne']

theorem subsetInclusion_rows (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i:ι) (he:0<subsetElem s t j):
    ∑ h∈s,subsetInclusion s t j {i,h}=(j:ℝ)*subsetInclusion s t j {i}:=by
  unfold subsetInclusion
  rw [←Finset.sum_div]
  have H:(∑ h∈s,subsetMass s t j {i,h})=∑ h∈s,subsetMass s t j (insert h {i}):=by
    apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.pair_comm]
  rw [H,subsetMass_sum_insert,mul_div_assoc]

theorem subsetCov_row_zero (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i:ι) (he:0<subsetElem s t j):
    ∑ h∈s,subsetCov s t j i h=0:=by
  unfold subsetCov
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,subsetInclusion_rows s t j i he,subsetInclusion_sum s t j he]
  ring

theorem subsetCov_symm (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i h:ι):
    subsetCov s t j i h=subsetCov s t j h i:=by
  unfold subsetCov
  rw [Finset.pair_comm,mul_comm (subsetInclusion s t j {i})]

theorem subsetCov_diagonal (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i:ι):
    subsetCov s t j i i=subsetInclusion s t j {i}*(1-subsetInclusion s t j {i}):=by
  unfold subsetCov
  rw [show ({i,i}:Finset ι)={i} by simp]
  ring

theorem subsetInclusion_bounds (s:Finset ι) (t:ι→ℝ) (j:ℕ) (K:Finset ι)
    (he:0<subsetElem s t j) (ht:∀ i∈s,0≤t i):
    0≤subsetInclusion s t j K ∧ subsetInclusion s t j K≤1:=by
  unfold subsetInclusion
  refine ⟨div_nonneg ?_ he.le,(div_le_one he).2 ?_⟩
  · unfold subsetMass
    apply Finset.sum_nonneg
    intro I hI
    split_ifs
    · exact Finset.prod_nonneg (fun i hi=>ht i ((Finset.mem_powersetCard.mp hI).1 hi))
    · exact le_rfl
  · unfold subsetMass subsetElem
    apply Finset.sum_le_sum
    intro I hI
    split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg (fun i hi=>ht i ((Finset.mem_powersetCard.mp hI).1 hi))

end YangEvenCuts
