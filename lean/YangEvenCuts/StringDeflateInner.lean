import YangEvenCuts.StringDeflateReindex
import YangEvenCuts.SectorColorSignErase
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n m:ℕ}

theorem stringEmbedPaired_inner (a:ℕ) (u v:PairedForm m a):
    inner (embedPaired u) (embedPaired v)=inner u v:=by
  classical
  unfold inner
  let T:Finset (DetIndex (2*m) (2*a)):=Finset.univ.image pairIndex
  have H:(∑ I:DetIndex (2*m) (2*a),star (embedPaired u I)*embedPaired v I)=
      ∑ I∈T,star (embedPaired u I)*embedPaired v I:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro I hI hT
    have h0:∀ J:DetIndex m a,pairIndex J≠I:=fun J H=>hT (Finset.mem_image.mpr ⟨J,Finset.mem_univ _,H⟩)
    simp [embedPaired_zero u I h0]
  rw [H]
  unfold T
  rw [Finset.sum_image (fun x _ y _ H=>pairIndex_injective m a H)]
  simp only [embedPaired_at]

theorem stringLocalFock_inner (e:Fin m↪Fin n) (S:Finset (Fin n))
    (he:(Finset.univ:Finset (Fin m)).map e=S) (a:ℕ) (f g:Finset (Fin n)→ℂ):
    Inner.inner ℂ (stringLocalFock e a f) (stringLocalFock e a g)=
      ∑ K∈S.powersetCard a,star (f K)*g K:=by
  unfold stringLocalFock
  rw [gradeEmbed_inner,stringEmbedPaired_inner,←he,Finset.powersetCard_map,Finset.sum_map]
  unfold inner stringLocalPaired
  symm
  apply Finset.sum_bij (fun I hI=>⟨I,(Finset.mem_powersetCard.mp hI).2⟩)
  · intro I hI
    exact Finset.mem_univ _
  · intro I hI J hJ H
    exact congrArg Subtype.val H
  · intro I hI
    exact ⟨I.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,I.property⟩,Subtype.eta I _⟩
  · intro I hI
    rfl

theorem stringBlock_inner (M:Finset (Fin (2*n))) (a:ℕ) (u v:PlaneFock n)
    (hM:∀ j∈M,subsetMate j∉M)
    (hv:∀ S,v S≠0→subsetSingles S=M∧S.card=M.card+2*a):
    Inner.inner ℂ u v=∑ K∈(sectorFreePlanes M).powersetCard a,
      star (u (M∪pairCoords K))*v (M∪pairCoords K):=by
  classical
  let T:Finset (Finset (Fin (2*n))):=((sectorFreePlanes M).powersetCard a).image (fun K=>M∪pairCoords K)
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  change (∑ S:Finset (Fin (2*n)),v S*star (u S))=_
  simp_rw [mul_comm (v _) (star (u _))]
  -- Use the second factor's support only.
  have H:(∑ S:Finset (Fin (2*n)),star (u S)*v S)=∑ S∈T,star (u S)*v S:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S hS hnot
    have hz:v S=0:=by
      by_contra H
      obtain ⟨hm,hc⟩:=hv S H
      have hfree:sectorFullPlanes S⊆sectorFreePlanes M:=by rw [←hm]; exact sectorFull_free S
      have hcard:=sectorFull_card S
      rw [hm,hc] at hcard
      have hc':(sectorFullPlanes S).card=a:=by omega
      apply hnot
      apply Finset.mem_image.mpr
      refine ⟨sectorFullPlanes S,Finset.mem_powersetCard.mpr ⟨hfree,hc'⟩,?_⟩
      rw [←hm,sectorFull_singles_union]
    rw [hz,mul_zero]
  rw [H]
  unfold T
  rw [Finset.sum_image]
  intro I hI J hJ h
  have hi:I⊆sectorFreePlanes M:=(Finset.mem_powersetCard.mp hI).1
  have hj:J⊆sectorFreePlanes M:=(Finset.mem_powersetCard.mp hJ).1
  exact (sectorBlock_full M I hM hi).symm.trans ((congrArg sectorFullPlanes h).trans (sectorBlock_full M J hM hj))

theorem stringBlock_tangent_coeff (z:Fin n→ℝ) (a:ℕ)
    (M:Finset (Fin (2*n))) (K:Finset (Fin n)) (hK:K⊆sectorFreePlanes M):
    wedgeFock (subsetPowerF (inversePairForm z) a) (fockDelta M) (M∪pairCoords K)=
      subsetPowerF (inversePairForm z) a (pairCoords K):=by
  have hMpair:Disjoint M (pairCoords K):=by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
    have hi: i∈K:=(coord_mem b i K).mp hk'
    have H:coord false i∉M∧coord true i∉M:=(sectorFree_mem M i).mp (hK hi)
    cases b
    · exact H.1 hk
    · exact H.2 hk
  rw [wedgeFock_even_comm_all (subsetPowerF (inversePairForm z) a) _ (gradeEmbed_even _ (even_two_mul a)),wedgeFock_delta_left,
    if_pos Finset.subset_union_left,Finset.union_sdiff_cancel_left hMpair,sector_pair_sign_right _ _ hMpair,one_mul]

end YangEvenCuts
