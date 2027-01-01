import YangEvenCuts.TransportDistributionMatching
namespace YangEvenCuts
open scoped BigOperators
/-- The newly explicit v3 lattice-density estimate: relative local errors
are summable uniformly because the comparison masses have total at most one. -/
theorem v3_lattice_density_sum {ι:Type*} (G:Finset ι) (p g:ι→ℝ) (δ:ℝ)
    (hδ:δ≤1/2) (hg:∀ i∈G,0≤g i)
    (hp:∑ i∈G,p i≤1) (hcompare:∀ i∈G,|p i-g i|≤δ*g i):
    (∑ i∈G,g i)≤2 := by
  have h (i:ι) (hi:i∈G):g i≤2*p i:=by
    have hl:= (abs_le.mp (hcompare i hi)).1
    have hh:=mul_le_mul_of_nonneg_right hδ (hg i hi)
    linarith
  calc
    _≤∑ i∈G,2*p i:=Finset.sum_le_sum h
    _=2*(∑ i∈G,p i):=by rw [Finset.mul_sum]
    _≤2:=by linarith

end YangEvenCuts
