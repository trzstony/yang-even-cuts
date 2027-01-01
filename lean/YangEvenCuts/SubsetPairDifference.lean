import YangEvenCuts.SubsetCovRows
import YangEvenCuts.SubsetSimplex
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

theorem subsetPairDifference (s:Finset ι) (x:ι→ℝ) (m:ℝ) (hs:∑ i∈s,x i=(s.card:ℝ)*m):
    ∑ i∈s,∑ h∈s,(x i-x h)^2=2*(s.card:ℝ)*subsetDeviation s m x:=by
  have h (i k:ι):(x i-x k)^2=(x i-m)^2-2*(x i-m)*(x k-m)+(x k-m)^2:=by ring
  have hsum:(∑ i∈s,(x i-m))=0:=by rw [Finset.sum_sub_distrib,hs,Finset.sum_const,nsmul_eq_mul,sub_self]
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hsum,mul_zero,Finset.sum_const_zero,sub_zero]
  have H1:(∑ i∈s,∑ _h∈s,(x i-m)^2)=(s.card:ℝ)*subsetDeviation s m x:=by
    unfold subsetDeviation
    simp only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
  have H2:(∑ i∈s,∑ h∈s,(x h-m)^2)=(s.card:ℝ)*subsetDeviation s m x:=by
    rw [Finset.sum_comm]
    exact H1
  rw [H1,H2]
  ring

theorem subsetPairDifference_transfer (s:Finset ι) (x y:ι→ℝ) (m p L:ℝ) (hL:0≤L)
    (hn:s.Nonempty) (hx:∑ i∈s,x i=(s.card:ℝ)*m) (hy:∑ i∈s,y i=(s.card:ℝ)*p)
    (hdiff:∀ i∈s,∀ h∈s,|x i-x h|≤L*|y i-y h|):
    subsetDeviation s m x≤L^2*subsetDeviation s p y:=by
  have H:(∑ i∈s,∑ h∈s,(x i-x h)^2)≤L^2*(∑ i∈s,∑ h∈s,(y i-y h)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h hh
    have hh':=pow_le_pow_left₀ (abs_nonneg (x i-x h)) (hdiff i hi h hh) 2
    rwa [sq_abs,mul_pow,sq_abs] at hh'
  rw [subsetPairDifference s x m hx,subsetPairDifference s y p hy] at H
  have hn0:0<(s.card:ℝ):=by exact_mod_cast (Finset.card_pos.mpr hn)
  apply le_of_mul_le_mul_left _ (show 0<2*(s.card:ℝ) by positivity)
  linarith only [H]

end YangEvenCuts
