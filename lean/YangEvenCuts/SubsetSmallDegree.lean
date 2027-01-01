import YangEvenCuts.SubsetElementary
namespace YangEvenCuts
open scoped BigOperators
variable {ι:Type*} [DecidableEq ι]

theorem subsetElem_zero (s:Finset ι) (t:ι→ℝ):subsetElem s t 0=1:=by simp [subsetElem]

theorem subsetElem_one (s:Finset ι) (t:ι→ℝ):subsetElem s t 1=∑ i∈s,t i:=by
  unfold subsetElem
  rw [Finset.powersetCard_one,Finset.sum_map]
  simp

end YangEvenCuts
