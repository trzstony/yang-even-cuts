import YangEvenCuts.SubsetCrossSupport
import YangEvenCuts.SubsetPairLowerError
import YangEvenCuts.InverseGram
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
variable {n:ℕ}

theorem subsetQ_coeff_normSq (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j) (I:Finset (Fin n)) (hI:I.card=j):
    ‖subsetQ t j (pairCoords I)‖^2=subsetLaw Finset.univ t j I:=by
  rw [subsetQ_coeff t ht j he I hI,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),norm_prod,mul_pow,inv_pow,Real.sq_sqrt he.le,←Finset.prod_pow]
  have H:(∏ i∈I,‖(Real.sqrt (t i):ℂ)‖^2)=∏ i∈I,t i:=by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (ht i)]
  rw [H,subsetLaw]
  ring

theorem subsetQ_ann_single_norm (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j) (b:Bool) (i:Fin n):
    ‖Reused.ann (coord b i) (subsetQ t j)‖^2=subsetInclusion Finset.univ t j {i}:=by
  let L:=(Finset.univ:Finset (Fin n)).powersetCard j
  let k:=coord b i
  have hA:physicalOrderedAnn ({k}:Finset (Fin (2*n))).sort=Reused.ann k:=by simp [physicalOrderedAnn]
  rw [←hA,physicalAnn_mass]
  have hsum:(∑ S:Finset (Fin (2*n)),if {k}⊆S then ‖subsetQ t j S‖^2 else 0)=
      ∑ S∈L.image pairCoords,if {k}⊆S then ‖subsetQ t j S‖^2 else 0:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S hS hn
    have H:subsetQ t j S=0:=by
      by_cases hc:S.card=2*j
      · apply subsetQ_nonpaired
        intro I hi
        exact hn (Finset.mem_image.mpr ⟨I,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by have H:=congrArg Finset.card hi; rw [pairCoords_card,hc] at H; omega⟩,hi⟩)
      · exact subsetQ_grade _ _ _ hc
    simp [H]
  rw [hsum,Finset.sum_image (fun a _ b _ h=>pairCoords_injective n h),←subsetLaw_include]
  apply Finset.sum_congr rfl
  intro I hI
  rw [subsetQ_coeff_normSq t ht j he I (Finset.mem_powersetCard.mp hI).2]
  simp only [Finset.singleton_subset_iff,k,coord_mem]

theorem subsetQ_ann_single_orthogonal (t:Fin n→ℝ) (j:ℕ) (i k:Fin (2*n)) (hne:i≠k):
    Inner.inner ℂ (Reused.ann i (subsetQ t j)) (Reused.ann k (subsetQ t j))=0:=by
  have hA (i:Fin (2*n)):physicalOrderedAnn ({i}:Finset (Fin (2*n))).sort=Reused.ann i:=by simp [physicalOrderedAnn]
  rw [←hA i,←hA k,PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro S hS
  by_cases hi:physicalOrderedAnn ({i}:Finset (Fin (2*n))).sort (subsetQ t j) S=0
  · rw [Finset.sort_singleton] at hi; simp [hi]
  · by_cases hk:physicalOrderedAnn ({k}:Finset (Fin (2*n))).sort (subsetQ t j) S=0
    · rw [Finset.sort_singleton] at hk; simp [hk]
    · obtain ⟨hd1,h1⟩:=subsetCross_ann_support t j {i} S hi
      obtain ⟨hd2,h2⟩:=subsetCross_ann_support t j {k} S hk
      have hcross:subsetCross ({i}:Finset (Fin (2*n))):=by
        intro a ha
        have h0:=Finset.mem_singleton.mp ha.1
        have h1:=Finset.mem_singleton.mp ha.2
        have H:=coord_eq_tags (h0.trans h1.symm)
        exact Bool.false_ne_true H.1
      have H:=subsetCross_support_unique {i} {k} S hcross hd1 hd2 h1 h2 (by simp)
      exact False.elim (hne (Finset.singleton_injective H))

theorem subsetQ_oneBody_diag (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (he:0<subsetElem Finset.univ t j) (b:Bool) (i:Fin n):
    inverseOneBodyGram (subsetQ t j) (coord b i) (coord b i)=(subsetInclusion Finset.univ t j {i}:ℂ):=by
  unfold inverseOneBodyGram
  rw [inner_self_eq_norm_sq_to_K]
  have H:=subsetQ_ann_single_norm t ht j he b i
  -- Norm-square equality as complex value
  rw [←RCLike.ofReal_pow,H]
  rfl

theorem subsetQ_oneBody_offdiag (t:Fin n→ℝ) (j:ℕ) (i k:Fin (2*n)) (hne:i≠k):
    inverseOneBodyGram (subsetQ t j) i k=0:=subsetQ_ann_single_orthogonal t j k i hne.symm

end YangEvenCuts
