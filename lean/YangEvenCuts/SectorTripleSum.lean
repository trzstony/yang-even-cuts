import YangEvenCuts.SectorPhaseSum
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 750000
variable {n:ℕ}

theorem sectorPair_complement (I:Finset (Fin n)):
    (Finset.univ:Finset (Fin (2*n)))\pairCoords I=pairCoords (Finset.univ\I):=by
  ext k
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  simp [coord_mem]

theorem sectorTriple_sum (r s:ℕ) (x y z:PlaneFock n) (hx:sectorPairedSupport r x) (hy:sectorPairedSupport s y):
    fullVolume x y z=
      ∑ K∈(Finset.univ:Finset (Fin n)).powersetCard (r+s),
        ∑ I∈K.powersetCard r,x (pairCoords I)*y (pairCoords (K\I))*z (pairCoords (Finset.univ\K)):=by
  classical
  change wedgeFock (wedgeFock x y) z Finset.univ=_
  rw [wedgeFock_top_coeff]
  let w:=wedgeFock x y
  have hw:=sectorPairedSupport_mul r s x y hx hy
  let A:=((Finset.univ:Finset (Fin n)).powersetCard (r+s)).image pairCoords
  have H:(∑ U:Finset (Fin (2*n)),shuffleSign U (Finset.univ\U)*w U*z (Finset.univ\U))=
      ∑ U∈A,shuffleSign U (Finset.univ\U)*w U*z (Finset.univ\U):=by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro U hU hn
    have hz':w U=0:=by
      by_contra hh
      obtain ⟨I,hi,rfl⟩:=hw U hh
      exact hn (Finset.mem_image.mpr ⟨I,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hi⟩,rfl⟩)
    simp [hz']
  change (∑ U:Finset (Fin (2*n)),shuffleSign U (Finset.univ\U)*w U*z (Finset.univ\U))=_
  rw [H]
  unfold A
  rw [Finset.sum_image (fun I _ J _ h=>pairCoords_injective n h)]
  apply Finset.sum_congr rfl
  intro K hK
  rw [inversePlaneSign K _ Finset.disjoint_sdiff,one_mul,sectorPair_complement]
  have hM:∀ k∈(∅:Finset (Fin (2*n))),subsetMate k∉(∅:Finset (Fin (2*n))):=by simp
  have hW:=sectorBlock_mul_coeff r x y ∅ K hx hM (by simp [sectorFreePlanes,sectorUsedPlanes])
  simp only [Finset.empty_union] at hW
  unfold w
  rw [hW]
  unfold sectorMul
  rw [Finset.sum_mul]

theorem sectorTriple_uniform (r s t:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s) (ht:0<t)
    (x y z:PlaneFock n) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (hpx:sectorPairedSupport r x) (hpy:sectorPairedSupport s y) (hpz:sectorPairedSupport t z)
    (hxy:‖wedgeFock x y‖^2=yang r s t) (hxz:‖wedgeFock x z‖^2=yang r t s):
    (∀ I:Finset (Fin n),I.card=r→‖x (pairCoords I)‖^2=1/(n.choose r:ℝ)) ∧
    (∀ I:Finset (Fin n),I.card=s→‖y (pairCoords I)‖^2=1/(n.choose s:ℝ)) ∧
    (∀ I:Finset (Fin n),I.card=t→‖z (pairCoords I)‖^2=1/(n.choose t:ℝ)):=by
  have hxn:sectorNormSq Finset.univ r (fun I=>x (pairCoords I))=1:=by rw [←sectorPairedSupport_norm r x hpx,hx,one_pow]
  have hyn:sectorNormSq Finset.univ s (fun I=>y (pairCoords I))=1:=by rw [←sectorPairedSupport_norm s y hpy,hy,one_pow]
  have hzn:sectorNormSq Finset.univ t (fun I=>z (pairCoords I))=1:=by rw [←sectorPairedSupport_norm t z hpz,hz,one_pow]
  rw [sectorPairedSupport_mul_norm r s x y hpx hpy] at hxy
  rw [sectorPairedSupport_mul_norm r t x z hpx hpz] at hxz
  have Hxy:=sector_uniform_eq (Finset.univ:Finset (Fin n)) r s t hr hs ht (by simpa using hn)
    (fun I=>x (pairCoords I)) (fun I=>y (pairCoords I)) (by rw [hxn]; norm_num) (by rw [hyn]; norm_num)
    (by rw [hxn,hyn,mul_one,mul_one]; exact hxy)
  have Hxz:=sector_uniform_eq (Finset.univ:Finset (Fin n)) r t s hr ht hs (by simp; omega)
    (fun I=>x (pairCoords I)) (fun I=>z (pairCoords I)) (by rw [hxn]; norm_num) (by rw [hzn]; norm_num)
    (by rw [hxn,hzn,mul_one,mul_one]; exact hxz)
  refine ⟨?_,?_,?_⟩
  · intro I hI
    simpa only [hxn,Finset.card_univ,Fintype.card_fin] using Hxy.1 I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hI⟩)
  · intro I hI
    simpa only [hyn,Finset.card_univ,Fintype.card_fin] using Hxy.2 I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hI⟩)
  · intro I hI
    simpa only [hzn,Finset.card_univ,Fintype.card_fin] using Hxz.2 I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hI⟩)

end YangEvenCuts
