import YangEvenCuts.SectorBlockWedge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

theorem sectorBlock_norm (M:Finset (Fin (2*n))) (k:ℕ) (x:PlaneFock n)
    (hM:∀ j∈M,subsetMate j∉M)
    (hx:∀ S,x S≠0→subsetSingles S=M ∧ S.card=M.card+2*k):
    ‖x‖^2=sectorNormSq (sectorFreePlanes M) k (fun K=>x (M∪pairCoords K)):=by
  classical
  let A:Finset (Finset (Fin (2*n))):=((sectorFreePlanes M).powersetCard k).image (fun K=>M∪pairCoords K)
  rw [EuclideanSpace.norm_sq_eq]
  have H:(∑ S:Finset (Fin (2*n)),‖x S‖^2)=∑ S∈A,‖x S‖^2:=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S hS hnot
    have hz:x S=0:=by
      by_contra H
      obtain ⟨hm,hc⟩:=hx S H
      have hfree:sectorFullPlanes S⊆sectorFreePlanes M:=by rw [←hm]; exact sectorFull_free S
      have hcard:=sectorFull_card S
      rw [hm,hc] at hcard
      have hc':(sectorFullPlanes S).card=k:=by omega
      apply hnot
      apply Finset.mem_image.mpr
      refine ⟨sectorFullPlanes S,Finset.mem_powersetCard.mpr ⟨hfree,hc'⟩,?_⟩
      rw [←hm,sectorFull_singles_union]
    simp [hz]
  rw [H]
  unfold A sectorNormSq
  rw [Finset.sum_image]
  intro I hI J hJ h
  have hi: I⊆sectorFreePlanes M:=(Finset.mem_powersetCard.mp hI).1
  have hj: J⊆sectorFreePlanes M:=(Finset.mem_powersetCard.mp hJ).1
  exact (sectorBlock_full M I hM hi).symm.trans ((congrArg sectorFullPlanes h).trans (sectorBlock_full M J hM hj))

theorem sectorPaired_restriction_norm (M:Finset (Fin (2*n))) (r:ℕ) (x:PlaneFock n):
    sectorNormSq (sectorFreePlanes M) r (fun I=>x (pairCoords I))≤‖x‖^2:=by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  unfold sectorNormSq
  have H: (∑ I∈(sectorFreePlanes M).powersetCard r,‖x (pairCoords I)‖^2)=∑ U∈((sectorFreePlanes M).powersetCard r).image pairCoords,‖x U‖^2:=by
    rw [Finset.sum_image (fun I _ J _ h=>pairCoords_injective n h)]
  rw [H]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)

theorem sectorBlock_mul_support (M:Finset (Fin (2*n))) (r k:ℕ) (x y:PlaneFock n)
    (hx:∀ U,x U≠0→∃ I:Finset (Fin n),I.card=r∧U=pairCoords I)
    (hy:∀ U,y U≠0→subsetSingles U=M ∧ U.card=M.card+2*k):
    ∀ S,wedgeFock x y S≠0→subsetSingles S=M ∧ S.card=M.card+2*(r+k):=by
  intro S hS
  rw [sector_wedgeFock_powerset] at hS
  have H:∃ I∈S.powerset,shuffleSign I (S\I)*x I*y (S\I)≠0:=by
    by_contra! H
    rw [Finset.sum_eq_zero H] at hS
    exact hS rfl
  obtain ⟨U,hU,hne⟩:=H
  have hxU:x U≠0:=fun h=>hne (by simp [h])
  have hyU:y (S\U)≠0:=fun h=>hne (by simp [h])
  obtain ⟨I,hi,he⟩:=hx U hxU
  obtain ⟨hm,hcard⟩:=hy (S\U) hyU
  have hsub:U⊆S:=Finset.mem_powerset.mp hU
  have hu:U∪(S\U)=S:=Finset.union_sdiff_of_subset hsub
  have hd:Disjoint U (S\U):=Finset.disjoint_sdiff
  constructor
  · rw [←hu,he,subsetSingles_union_paired _ _ (he ▸ hd)]
    simpa only [he] using hm
  · have H:=Finset.card_union_of_disjoint hd
    rw [hu,hcard,he,pairCoords_card,hi] at H
    omega

theorem sectorBlock_bound (M:Finset (Fin (2*n))) (r k t:ℕ) (x y:PlaneFock n)
    (hM:∀ j∈M,subsetMate j∉M) (hn:(sectorFreePlanes M).card=r+k+t)
    (hx:∀ U,x U≠0→∃ I:Finset (Fin n),I.card=r∧U=pairCoords I)
    (hy:∀ U,y U≠0→subsetSingles U=M ∧ U.card=M.card+2*k):
    ‖wedgeFock x y‖^2≤yang r k t*sectorNormSq (sectorFreePlanes M) r (fun I=>x (pairCoords I))*‖y‖^2:=by
  rw [sectorBlock_norm M (r+k) _ hM (sectorBlock_mul_support M r k x y hx hy),
    sectorBlock_norm M k y hM hy]
  have H:=sector_paired_bound (sectorFreePlanes M) r k t hn (fun I=>x (pairCoords I)) (fun J=>y (M∪pairCoords J))
  refine le_trans (le_of_eq ?_) H
  apply sectorNormSq_eq
  intro K hK
  exact sectorBlock_mul_coeff r x y M K hx hM (Finset.mem_powersetCard.mp hK).1

end YangEvenCuts
