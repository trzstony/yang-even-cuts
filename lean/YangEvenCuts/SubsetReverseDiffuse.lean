import YangEvenCuts.SubsetInclusionBound
import YangEvenCuts.SubsetRemainingMean
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 600000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem subsetElem_neighbor_lower (s:Finset ι) (t:ι→ℝ) (j:ℕ) (hj:1≤j)
    (ht:∀ i∈s,0≤t i) (hsum:∑ i∈s,t i≤1):
    (j:ℝ)*subsetElem s t j≤subsetElem s t (j-1):=by
  let k:=j-1
  have hk:k+1=j:=by unfold k; omega
  have hsum2:(∑ i∈s,t i*subsetElem (s.erase i) t k)=((k+1:ℕ):ℝ)*subsetElem s t (k+1):=by
    have HH (i:ι) (hi:i∈s):t i*subsetElem (s.erase i) t k=subsetMass s t (k+1) {i}:=by
      rw [subsetMass_exact s t (k+1) {i} (Finset.singleton_subset_iff.mpr hi),Finset.prod_singleton,Finset.card_singleton,Finset.sdiff_singleton_eq_erase,
        show ((↑(k+1:ℕ):ℤ)-↑(1:ℕ))=(k:ℤ) by omega,subsetElemZ,ite_eq_left (Int.natCast_nonneg _),Int.toNat_natCast]
    rw [Finset.sum_congr rfl HH,show (∑ i∈s,subsetMass s t (k+1) {i})=((k+1:ℕ):ℝ)*subsetMass s t (k+1) ∅ from subsetMass_sum_insert s t (k+1) ∅,subsetMass_empty]
  have hsub (i:ι) (hi:i∈s):subsetElem (s.erase i) t k≤subsetElem s t k:=by
    unfold subsetElem
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro I hI
      exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hI).1.trans (Finset.erase_subset _ _),(Finset.mem_powersetCard.mp hI).2⟩
    · intro I hI _
      exact Finset.prod_nonneg (fun z hz=>ht z ((Finset.mem_powersetCard.mp hI).1 hz))
  have H:∑ i∈s,t i*subsetElem (s.erase i) t k≤subsetElem s t k:=by
    calc
      _≤∑ i∈s,t i*subsetElem s t k:=Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hsub i hi) (ht i hi))
      _=(∑ i∈s,t i)*subsetElem s t k:=by rw [Finset.sum_mul]
      _≤_:=mul_le_of_le_one_left (subsetElem_nonneg _ _ ht _) hsum
  rw [hsum2,hk] at H
  exact H

theorem subsetReverse_pair_diff (s:Finset ι) (t:ι→ℝ) (r:ℕ) (hr:1≤r)
    (ht:∀ i∈s,0≤t i) (hsum:∑ i∈s,t i=1) (he:0<subsetElem s t r)
    (hπ:∀ i∈s,subsetInclusion s t r {i}≤3/8):
    ∀ i∈s,∀ h∈s,|t i-t h| ≤(4/(r:ℝ))*|subsetInclusion s t r {i}-subsetInclusion s t r {h}|:=by
  intro i hi h hh
  by_cases heq:i=h
  · subst h; simp
  let R:=(s.erase i).erase h
  let a:=subsetElemZ R t (r:ℤ)
  let b:=subsetElemZ R t ((r:ℤ)-1)
  let c:=subsetElemZ R t ((r:ℤ)-2)
  let E:=subsetElem s t r
  obtain ⟨hpi,hph,hpih,hE⟩:=subsetInclusion_pair_formulas s t r i h hi hh heq he
  have hRs:R⊆s:=(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hRsum:∑ k∈R,t k≤1:=by rw [←hsum]; exact Finset.sum_le_sum_of_subset_of_nonneg hRs (fun k hk _=>ht k hk)
  have ha:a=subsetElem R t r:=by unfold a subsetElemZ; simp
  have hb:b=subsetElem R t (r-1):=by unfold b subsetElemZ; rw [ite_eq_left (by omega),show ((r:ℤ)-1).toNat=r-1 by omega]
  have hab:(r:ℝ)*a≤b:=by rw [ha,hb]; exact subsetElem_neighbor_lower R t r hr (fun k hk=>ht k (hRs hk)) hRsum
  have hc:0≤c:=subsetElemZ_nonneg _ _ (fun k hk=>ht k (hRs hk)) _
  have hcross:0≤t i*t h*c:=by positivity [ht i hi,ht h hh]
  have hpi':subsetInclusion s t r {i}≤3/8:=hπ i hi
  have hph':subsetInclusion s t r {h}≤3/8:=hπ h hh
  rw [hpi] at hpi'
  rw [hph] at hph'
  have h1: t i*(b+t h*c)≤(3/8:ℝ)*E:=(div_le_iff₀ he).mp hpi'
  have h2: t h*(b+t i*c)≤(3/8:ℝ)*E:=(div_le_iff₀ he).mp hph'
  change E=a+(t i+t h)*b+t i*t h*c at hE
  have hA:E/4≤a:=by nlinarith only [h1,h2,hE,hcross]
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have hratio:(r:ℝ)/4≤b/E:=by
    apply (le_div_iff₀ he).2
    have H:=mul_le_mul_of_nonneg_left hA hr0.le
    nlinarith only [H,hab]
  have HD:subsetInclusion s t r {i}-subsetInclusion s t r {h}=(t i-t h)*b/E:=
    (subsetInclusion_covariance s t r i h hi hh heq he ht).1
  rw [HD,mul_div_assoc,abs_mul,abs_of_nonneg (by linarith :0≤b/E)]
  have H:|t i-t h| *(r:ℝ)/4≤|t i-t h| *(b/E):=by
    nlinarith only [mul_le_mul_of_nonneg_left hratio (abs_nonneg (t i-t h))]
  have H2:=mul_le_mul_of_nonneg_left H (show 0≤4/(r:ℝ) by positivity)
  calc
    _=(4/(r:ℝ))*(|t i-t h| *(r:ℝ)/4):=by field_simp
    _≤_:=H2

theorem subsetReverse_deviation (s:Finset ι) (t:ι→ℝ) (r:ℕ) (hr:1≤r) (hs:s.Nonempty)
    (ht:∀ i∈s,0≤t i) (hsum:∑ i∈s,t i=1) (he:0<subsetElem s t r)
    (hπ:∀ i∈s,subsetInclusion s t r {i}≤3/8):
    (r:ℝ)^2*subsetDeviation s (1/(s.card:ℝ)) t≤
      16*subsetDeviation s ((r:ℝ)/(s.card:ℝ)) (fun i=>subsetInclusion s t r {i}):=by
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have hc:0<(s.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hs
  have hX:(∑ i∈s,t i)=(s.card:ℝ)*(1/(s.card:ℝ)):=by rw [hsum]; field_simp
  have hY:(∑ i∈s,subsetInclusion s t r {i})=(s.card:ℝ)*((r:ℝ)/(s.card:ℝ)):=by
    rw [subsetInclusion_sum s t r he]; field_simp
  have H:=subsetPairDifference_transfer s t (fun i=>subsetInclusion s t r {i}) _ _ (4/(r:ℝ)) (by positivity) hs hX hY
    (subsetReverse_pair_diff s t r hr ht hsum he hπ)
  have H2:=mul_le_mul_of_nonneg_left H (sq_nonneg (r:ℝ))
  refine H2.trans_eq ?_
  field_simp
  <;> ring

end YangEvenCuts
