import YangEvenCuts.SubsetInclusionRatio
import YangEvenCuts.SubsetPairDifference
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem subsetInclusion_diff_bound (s:Finset ι) (t:ι→ℝ) (j:ℕ) (hs:4≤s.card)
    (hj:1≤j) (hjn:j≤s.card) (ht:∀ i∈s,0≤t i) (hsum:∑ i∈s,t i=1)
    (he:((s.card.choose j:ℝ)*(1/(s.card:ℝ))^j)/2≤subsetElem s t j):
    ∀ i∈s,∀ h∈s,|subsetInclusion s t j {i}-subsetInclusion s t j {h}|≤2*Real.exp 3*(j:ℝ)*|t i-t h|:=by
  let n:=s.card
  let E:=subsetElem s t j
  let e:ℝ:=(n.choose j:ℝ)*(1/(n:ℝ))^j
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have he0:0<e:=mul_pos (by exact_mod_cast Nat.choose_pos hjn) (by positivity)
  have hE:0<E:=lt_of_lt_of_le (by positivity :0<e/2) he
  intro i hi h hh
  by_cases hne:i=h
  · subst h; simp
  let R:=(s.erase i).erase h
  have hR:R.card=n-2:=by unfold R n; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne,hh⟩),Finset.card_erase_of_mem hi]; omega
  have hRs:R⊆s:=Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hRn:R.Nonempty:=Finset.card_pos.mp (by omega)
  let m:=∑ k∈R,t k
  have hm0:0≤m:=Finset.sum_nonneg (fun k hk=>ht k (hRs hk))
  have hm1:m≤1:=by rw [←hsum]; exact Finset.sum_le_sum_of_subset_of_nonneg hRs (fun k hk _=>ht k hk)
  let b:=subsetElemZ R t ((j:ℤ)-1)
  have hb: b=subsetElem R t (j-1):=by unfold b subsetElemZ; rw [ite_eq_left (by omega),show ((j:ℤ)-1).toNat=j-1 by omega]
  have hb0:0≤b:=subsetElemZ_nonneg _ _ (fun k hk=>ht k (hRs hk)) _
  have H:=subsetElem_uniform_upper R m hRn hm0 t (fun k hk=>ht k (hRs hk)) rfl (j-1)
  rw [hR,←hb] at H
  have Hb:=H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity :0≤m/((n-2:ℕ):ℝ))
    (div_le_div_of_nonneg_right hm1 (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _))
  have Hb2:=Hb.trans (subset_choose_inclusion_ratio n j hs hj hjn)
  have hratio:b/E≤2*Real.exp 3*(j:ℝ):=by
    apply (div_le_iff₀ hE).2
    change b≤Real.exp 3*(j:ℝ)*e at Hb2
    have HH:=mul_le_mul_of_nonneg_left he (show 0≤2*Real.exp 3*(j:ℝ) by positivity)
    change _≤2*Real.exp 3*(j:ℝ)*E at HH
    linarith only [Hb2,HH]
  have Hdiff:subsetInclusion s t j {i}-subsetInclusion s t j {h}=(t i-t h)*b/E:=
    (subsetInclusion_covariance s t j i h hi hh hne hE ht).1
  rw [Hdiff,mul_div_assoc,abs_mul,abs_of_nonneg (div_nonneg hb0 hE.le)]
  exact (mul_le_mul_of_nonneg_left hratio (abs_nonneg _)).trans_eq (mul_comm _ _)

end YangEvenCuts

namespace YangEvenCuts
open scoped BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem subsetInclusion_deviation_bound (s:Finset ι) (t:ι→ℝ) (j:ℕ) (hs:4≤s.card)
    (hj:1≤j) (hjn:j≤s.card) (ht:∀ i∈s,0≤t i) (hsum:∑ i∈s,t i=1)
    (he:((s.card.choose j:ℝ)*(1/(s.card:ℝ))^j)/2≤subsetElem s t j):
    subsetDeviation s ((j:ℝ)/(s.card:ℝ)) (fun i=>subsetInclusion s t j {i})≤
      (2*Real.exp 3*(j:ℝ))^2*subsetDeviation s (1/(s.card:ℝ)) t:=by
  have hn0:0<(s.card:ℝ):=by exact_mod_cast (show 0<s.card by omega)
  have he0:0<subsetElem s t j:=lt_of_lt_of_le (by
    have h:0<(s.card.choose j:ℝ):=by exact_mod_cast Nat.choose_pos hjn
    positivity) he
  apply subsetPairDifference_transfer s _ t _ _ _ (by positivity) (Finset.card_pos.mp (by omega))
  · rw [subsetInclusion_sum s t j he0]
    field_simp
  · rw [hsum]
    field_simp
  · exact subsetInclusion_diff_bound s t j hs hj hjn ht hsum he

end YangEvenCuts
