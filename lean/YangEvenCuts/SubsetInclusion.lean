import YangEvenCuts.SubsetLogConcave
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

noncomputable def subsetMass (s:Finset ι) (t:ι→ℝ) (j:ℕ) (K:Finset ι):ℝ:=
  ∑ I∈s.powersetCard j,if K⊆I then ∏ i∈I,t i else 0

theorem subsetMass_exact (s:Finset ι) (t:ι→ℝ) (j:ℕ) (K:Finset ι) (hK:K⊆s):
    subsetMass s t j K=(∏ i∈K,t i)*subsetElemZ (s\K) t ((j:ℤ)-(K.card:ℤ)):=by
  by_cases hj:K.card≤j
  · unfold subsetMass subsetElemZ
    rw [ite_eq_left (by omega),show ((j:ℤ)-(K.card:ℤ)).toNat=j-K.card by omega]
    unfold subsetElem
    rw [Finset.mul_sum,←Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun J _=>K∪J)
    · intro J hJ
      obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hJ
      have hd:Disjoint K J:=Finset.disjoint_left.mpr (fun k hk hkj=>(Finset.mem_sdiff.mp (hsub hkj)).2 hk)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset hK (hsub.trans Finset.sdiff_subset),?_⟩,Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hd,hcard]
      omega
    · intro J hJ L hL he
      have hJsub: J⊆s\K:=(Finset.mem_powersetCard.mp hJ).1
      have hLsub: L⊆s\K:=(Finset.mem_powersetCard.mp hL).1
      have hdJ:Disjoint K J:=Finset.disjoint_left.mpr (fun k hk hkj=>(Finset.mem_sdiff.mp (hJsub hkj)).2 hk)
      have hdL:Disjoint K L:=Finset.disjoint_left.mpr (fun k hk hkl=>(Finset.mem_sdiff.mp (hLsub hkl)).2 hk)
      have H:=congrArg (fun S:Finset ι=>S\K) he
      simpa [Finset.union_sdiff_cancel_left hdJ,Finset.union_sdiff_cancel_left hdL] using H
    · intro I hI
      obtain ⟨hI',hKI⟩:=Finset.mem_filter.mp hI
      obtain ⟨hIs,hIc⟩:=Finset.mem_powersetCard.mp hI'
      refine ⟨I\K,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.union_sdiff_of_subset hKI⟩
      · intro i hi
        exact Finset.mem_sdiff.mpr ⟨hIs (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
      · rw [Finset.card_sdiff_of_subset hKI,hIc]
    · intro J hJ
      have hsub: J⊆s\K:=(Finset.mem_powersetCard.mp hJ).1
      have hd:Disjoint K J:=Finset.disjoint_left.mpr (fun k hk hkj=>(Finset.mem_sdiff.mp (hsub hkj)).2 hk)
      rw [Finset.prod_union hd]
  · unfold subsetElemZ subsetMass
    rw [ite_eq_right (by omega),mul_zero]
    apply Finset.sum_eq_zero
    intro I hI
    apply ite_eq_right
    intro h
    have hh:=Finset.card_le_card h
    rw [(Finset.mem_powersetCard.mp hI).2] at hh
    omega

noncomputable def subsetInclusion (s:Finset ι) (t:ι→ℝ) (j:ℕ) (K:Finset ι):ℝ:=
  subsetMass s t j K/subsetElem s t j

noncomputable def subsetCov (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i h:ι):ℝ:=
  subsetInclusion s t j {i,h}-subsetInclusion s t j {i}*subsetInclusion s t j {h}

theorem subset_pair_expansion (s:Finset ι) (t:ι→ℝ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h) (k:ℤ):
    let R:=(s.erase i).erase h
    subsetElemZ s t k=subsetElemZ R t k+(t i+t h)*subsetElemZ R t (k-1)+t i*t h*subsetElemZ R t (k-2):=by
  let R:=(s.erase i).erase h
  have hh':h∈s.erase i:=Finset.mem_erase.mpr ⟨Ne.symm hne,hh⟩
  have hiR:i∉R:=fun he=>Finset.notMem_erase i s (Finset.mem_of_mem_erase he)
  have hhR:h∉R:=Finset.notMem_erase _ _
  have he:s=insert i (insert h R):=by rw [show insert h R=s.erase i from Finset.insert_erase hh',Finset.insert_erase hi]
  have hnot:i∉insert h R:=by simp [hne,hiR]
  change subsetElemZ s t k=_
  conv_lhs=>rw [he,subsetElemZ_insert _ _ _ hnot,subsetElemZ_insert _ _ _ hhR,subsetElemZ_insert _ _ _ hhR]
  rw [show k-1-1=k-2 by omega]
  ring

theorem subset_sdiff_pair (s:Finset ι) (i h:ι):
    s\{i,h}=(s.erase i).erase h:=by
  ext k
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
  tauto

theorem subsetInclusion_pair_formulas (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h)
    (he:0<subsetElem s t j):
    let R:=(s.erase i).erase h
    let a:=subsetElemZ R t j
    let b:=subsetElemZ R t ((j:ℤ)-1)
    let c:=subsetElemZ R t ((j:ℤ)-2)
    let E:=subsetElem s t j
    subsetInclusion s t j {i}=t i*(b+t h*c)/E ∧
    subsetInclusion s t j {h}=t h*(b+t i*c)/E ∧
    subsetInclusion s t j {i,h}=t i*t h*c/E ∧
    E=a+(t i+t h)*b+t i*t h*c:=by
  let R:=(s.erase i).erase h
  have hh':h∈s.erase i:=Finset.mem_erase.mpr ⟨Ne.symm hne,hh⟩
  have hi':i∈s.erase h:=Finset.mem_erase.mpr ⟨hne,hi⟩
  have hR1:s.erase i=insert h R:=(Finset.insert_erase hh').symm
  have hR2:s.erase h=insert i R:=by
    have he:(s.erase i).erase h=(s.erase h).erase i:=by ext k; simp only [Finset.mem_erase]; tauto
    unfold R
    rw [he,Finset.insert_erase hi']
  have hhR:h∉R:=Finset.notMem_erase _ _
  have hiR:i∉R:=fun H=>Finset.notMem_erase i s (Finset.mem_of_mem_erase H)
  have hpair:({i,h}:Finset ι)⊆s:=Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hh⟩
  refine ⟨?_,?_,?_,?_⟩
  · unfold subsetInclusion
    rw [subsetMass_exact s t j {i} (Finset.singleton_subset_iff.mpr hi),Finset.prod_singleton,Finset.card_singleton,Finset.sdiff_singleton_eq_erase,hR1,subsetElemZ_insert R t h hhR]
    simp only [Nat.cast_one,show (j:ℤ)-1-1=(j:ℤ)-2 by omega,Finset.erase_insert hhR]
  · unfold subsetInclusion
    rw [subsetMass_exact s t j {h} (Finset.singleton_subset_iff.mpr hh),Finset.prod_singleton,Finset.card_singleton,Finset.sdiff_singleton_eq_erase,hR2,subsetElemZ_insert R t i hiR]
    simp only [Nat.cast_one,show (j:ℤ)-1-1=(j:ℤ)-2 by omega,Finset.erase_insert hhR]
    rfl
  · unfold subsetInclusion
    rw [subsetMass_exact s t j {i,h} hpair,Finset.prod_insert (by simpa using hne),Finset.prod_singleton,Finset.card_pair hne,subset_sdiff_pair]
    norm_num
  · have H:=subset_pair_expansion s t i h hi hh hne (j:ℤ)
    rw [subsetElemZ,ite_eq_left (Int.natCast_nonneg _),Int.toNat_natCast] at H
    exact H

theorem subsetInclusion_covariance (s:Finset ι) (t:ι→ℝ) (j:ℕ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h)
    (he:0<subsetElem s t j) (ht:∀ k∈s,0≤t k):
    let R:=(s.erase i).erase h
    let a:=subsetElemZ R t j
    let b:=subsetElemZ R t ((j:ℤ)-1)
    let c:=subsetElemZ R t ((j:ℤ)-2)
    let E:=subsetElem s t j
    subsetInclusion s t j {i}-subsetInclusion s t j {h}=(t i-t h)*b/E ∧
    subsetCov s t j i h=t i*t h*(a*c-b^2)/E^2 ∧ subsetCov s t j i h≤0:=by
  let R:=(s.erase i).erase h
  let a:=subsetElemZ R t j
  let b:=subsetElemZ R t ((j:ℤ)-1)
  let c:=subsetElemZ R t ((j:ℤ)-2)
  let E:=subsetElem s t j
  obtain ⟨hpi,hph,hpih,hE⟩:=subsetInclusion_pair_formulas s t j i h hi hh hne he
  change subsetInclusion s t j {i}=t i*(b+t h*c)/E at hpi
  change subsetInclusion s t j {h}=t h*(b+t i*c)/E at hph
  change subsetInclusion s t j {i,h}=t i*t h*c/E at hpih
  change E=a+(t i+t h)*b+t i*t h*c at hE
  have hcov:subsetCov s t j i h=t i*t h*(a*c-b^2)/E^2:=by
    unfold subsetCov
    rw [hpi,hph,hpih]
    have hE0:E≠0:=he.ne'
    field_simp [hE0]
    rw [hE]
    ring
  have hLC:=subsetElemZ_strongLC R t (fun k hk=>ht k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
    ((j:ℤ)-1) ((j:ℤ)-1) le_rfl
  change subsetElemZ R t ((j:ℤ)-1-1)*subsetElemZ R t ((j:ℤ)-1+1)≤b*b at hLC
  rw [show (j:ℤ)-1-1=(j:ℤ)-2 by omega,show (j:ℤ)-1+1=(j:ℤ) by omega] at hLC
  change c*a≤b*b at hLC
  refine ⟨?_,hcov,?_⟩
  · rw [hpi,hph,←sub_div]
    congr 1
    ring
  · rw [hcov]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ht i hi) (ht h hh)) (by nlinarith only [hLC])) (sq_nonneg _)

end YangEvenCuts
