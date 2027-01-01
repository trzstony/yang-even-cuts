import YangEvenCuts.RigidityMaskBound
import YangEvenCuts.SubsetOmission
import YangEvenCuts.SubsetInclusionBound
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityDual_avoid_inclusion (t:Fin n→ℝ) (ht:∀ i,0≤t i) (m c:ℕ) (hn:m+c=n)
    (he:0<subsetElem Finset.univ t m) (i h:Fin n) (hne:i≠h):
    sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>rigidityDual (subsetQ t m) (pairCoords I))=
      subsetInclusion Finset.univ t m {i,h}:=by
  classical
  unfold sectorNormSq
  rw [←subsetLaw_include,←Finset.sum_filter]
  apply Finset.sum_bij (fun I _=>Finset.univ\I)
  · intro I hI
    obtain ⟨hs,hcard⟩:=Finset.mem_powersetCard.mp hI
    have hi:i∉I:=fun H=>(Finset.mem_erase.mp (Finset.mem_erase.mp (hs H)).2).1 rfl
    have hh:h∉I:=fun H=>(Finset.mem_erase.mp (hs H)).1 rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hcard]; omega
    · intro j hj
      rw [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hh⟩
  · intro I hI J hJ H
    have HH:=congrArg (fun S:Finset (Fin n)=>Finset.univ\S) H
    have He (S:Finset (Fin n)):Finset.univ\(Finset.univ\S)=S:=by ext j; simp
    rwa [He,He] at HH
  · intro J hJ
    obtain ⟨hJm,hJinc⟩:=Finset.mem_filter.mp hJ
    have hcard: J.card=m:=(Finset.mem_powersetCard.mp hJm).2
    refine ⟨Finset.univ\J,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro j hj
      have H: j∉J:=(Finset.mem_sdiff.mp hj).2
      exact Finset.mem_erase.mpr ⟨fun e=>H (e.symm ▸ hJinc (by simp)),Finset.mem_erase.mpr ⟨fun e=>H (e.symm ▸ hJinc (by simp)),Finset.mem_univ _⟩⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hcard]; omega
    · ext j
      simp
  · intro I hI
    rw [rigidityDual_pair_coeff,subsetQ_coeff_normSq t ht m he]
    have hcard: I.card=c:=(Finset.mem_powersetCard.mp hI).2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hcard]
    omega

theorem rigidityReference_Q_avoid (t:Fin n→ℝ) (ht:∀ i,0≤t i) (c:ℕ) (hc:0<subsetElem Finset.univ t c)
    (i h:Fin n) (hne:i≠h) (hRel:ℝ)
    (hη:0≤hRel)
    (herr:|subsetElem ((Finset.univ.erase i).erase h) t c/subsetElem Finset.univ t c-
      ((n:ℝ)-c)*((n:ℝ)-c-1)/((n:ℝ)*((n:ℝ)-1))|≤
        (((n:ℝ)-c)*((n:ℝ)-c-1)/((n:ℝ)*((n:ℝ)-1)))*hRel):
    sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>subsetQ t c (pairCoords I))≤
      ((n:ℝ)-c)*((n:ℝ)-c-1)/((n:ℝ)*((n:ℝ)-1))*(1+hRel):=by
  rw [stringLocal_avoid_mass _ t ht c hc]
  nlinarith only [(abs_le.mp herr).2]

theorem rigidityReference_dual_avoid (t:Fin n→ℝ) (ht:∀ i,0≤t i) (m c:ℕ) (hn:m+c=n)
    (he:0<subsetElem Finset.univ t m) (i h:Fin n) (hne:i≠h)
    (ε:ℝ) (hε:0≤ε)
    (hinc:∀ j:Fin n,subsetInclusion Finset.univ t m {j}≤(m:ℝ)/n+ε):
    sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>rigidityDual (subsetQ t m) (pairCoords I))≤
      ((m:ℝ)/n+ε)^2:=by
  rw [rigidityDual_avoid_inclusion t ht m c hn he i h hne]
  have H:=subsetInclusion_covariance (Finset.univ:Finset (Fin n)) t m i h (Finset.mem_univ _) (Finset.mem_univ _) hne he (fun j _=>ht j)
  have h1:=subsetInclusion_bounds (Finset.univ:Finset (Fin n)) t m {i} he (fun j _=>ht j)
  have h2:=subsetInclusion_bounds (Finset.univ:Finset (Fin n)) t m {h} he (fun j _=>ht j)
  rw [pow_two]
  have HH:=H.2.2
  unfold subsetCov at HH
  exact (sub_nonpos.mp HH).trans (mul_le_mul (hinc i) (hinc h) h2.1 (by positivity))

theorem rigidity_flat_inclusion_additive (n m:ℕ) (hn:2≤n) (hm:m≤n) (ε:ℝ) (hε:0≤ε):
    ((m:ℝ)/n+ε)^2≤(m:ℝ)*((m:ℝ)-1)/((n:ℝ)*((n:ℝ)-1)) + 1/((n:ℝ)-1)+2*ε+ε^2:=by
  have Hn:(2:ℝ)≤n:=by exact_mod_cast hn
  have Hm:(m:ℝ)≤n:=by exact_mod_cast hm
  have hN:0<(n:ℝ):=by linarith
  have hN1:0<(n:ℝ)-1:=by linarith
  have hratio:(m:ℝ)/n≤1:=(div_le_one hN).mpr Hm
  have H:(m:ℝ)^2/n^2-(m:ℝ)*((m:ℝ)-1)/((n:ℝ)*((n:ℝ)-1))=
      (m:ℝ)*((n:ℝ)-m)/((n:ℝ)^2*((n:ℝ)-1)):=by field_simp; ring
  have H':(m:ℝ)*((n:ℝ)-m)/((n:ℝ)^2*((n:ℝ)-1))≤1/((n:ℝ)-1):=by
    have HH: (m:ℝ)*((n:ℝ)-m)≤(n:ℝ)^2:=by
      have H:=mul_le_mul Hm (show (n:ℝ)-m≤n by linarith [Nat.cast_nonneg (α:=ℝ) m]) (sub_nonneg.mpr Hm) hN.le
      simpa [pow_two] using H
    calc
      _≤(n:ℝ)^2/((n:ℝ)^2*((n:ℝ)-1)):=div_le_div_of_nonneg_right HH (by positivity)
      _=_:=by field_simp
  have H2:((m:ℝ)/n)^2=(m:ℝ)^2/n^2:=div_pow _ _ _
  nlinarith only [H,H',H2,mul_nonneg hε (sub_nonneg.mpr hratio)]

end YangEvenCuts
