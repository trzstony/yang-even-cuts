import YangEvenCuts.RigidityIndex
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def rigidityAvoid (c:ℕ) (R:PlaneFock n) (M:Finset (Fin (2*n))):ℝ:=
  sectorNormSq (sectorFreePlanes M) c (fun I=>R (pairCoords I))

theorem rigidityAvoid_nonneg (c:ℕ) (R:PlaneFock n) (M:Finset (Fin (2*n))):0≤rigidityAvoid c R M:=sectorNormSq_nonneg _ _ _

theorem rigidityAvoid_mono (c:ℕ) (R:PlaneFock n) (M:Finset (Fin (2*n))) (i h:Fin n)
    (hi:i∈sectorUsedPlanes M) (hh:h∈sectorUsedPlanes M):
    rigidityAvoid c R M≤sectorNormSq (((Finset.univ:Finset (Fin n)).erase i).erase h) c (fun I=>R (pairCoords I)):=by
  unfold rigidityAvoid sectorNormSq
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro I hI
    obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hI
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,hcard⟩
    intro j hj
    have H: j∉sectorUsedPlanes M:=(Finset.mem_sdiff.mp (hsub hj)).2
    exact Finset.mem_erase.mpr ⟨fun e=>H (e.symm ▸ hh),Finset.mem_erase.mpr ⟨fun e=>H (e.symm ▸ hi),Finset.mem_univ _⟩⟩
  · intro I hI hn
    exact sq_nonneg _

theorem rigidityAvoid_uniform (c:ℕ) (R:PlaneFock n) (M:Finset (Fin (2*n))) (d:ℕ) (hd:0<d)
    (hm:∀ j∈M,subsetMate j∉M) (hcard:M.card=2*d)
    (L:ℝ) (hL:∀ i h:Fin n,i≠h→sectorNormSq (((Finset.univ:Finset (Fin n)).erase i).erase h) c (fun I=>R (pairCoords I))≤L):
    rigidityAvoid c R M≤L:=by
  have H:(sectorUsedPlanes M).card=2*d:=by rw [sectorUsed_card M hm,hcard]
  have H':1<(sectorUsedPlanes M).card:=by omega
  obtain ⟨i,hi,h,hh,hne⟩:=Finset.one_lt_card.mp H'
  exact (rigidityAvoid_mono c R M i h hi hh).trans (hL i h hne)

theorem rigidityMask_exact_bound (c a b d:ℕ) (hn:n=c+a+b) (hd:d≤a) (hb:d≤b)
    (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport a x)
    (M:Finset (Fin (2*n))) (hM:∀ j∈M,subsetMate j∉M) (hcard:M.card=2*d):
    ‖wedgeFock R (subsetSector M x)‖^2≤yang c (a-d) (b-d)*rigidityAvoid c R M*‖subsetSector M x‖^2:=by
  have hN:(sectorFreePlanes M).card=c+(a-d)+(b-d):=by rw [sectorFree_card M hM,hcard]; omega
  have hxs:∀ S,subsetSector M x S≠0→subsetSingles S=M∧S.card=M.card+2*(a-d):=by
    intro S h
    obtain ⟨h1,h2⟩:=sectorNorm_mask_support M x S h
    refine ⟨h1,?_⟩
    rw [hx _ h2,hcard]
    omega
  exact sectorBlock_bound M c (a-d) (b-d) R (subsetSector M x) hM hN hR hxs

theorem rigidityMask_zero_over (c a b d:ℕ) (hn:n=c+a+b) (hb:b<d)
    (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport a x)
    (M:Finset (Fin (2*n))) (hcard:M.card=2*d):
    wedgeFock R (subsetSector M x)=0:=by
  ext S
  by_contra H
  rw [sector_wedgeFock_powerset] at H
  have H':∃ U∈S.powerset,shuffleSign U (S\U)*R U*(subsetSector M x) (S\U)≠0:=by
    by_contra! HH
    rw [Finset.sum_eq_zero HH] at H
    exact H rfl
  obtain ⟨U,hU,hterm⟩:=H'
  obtain ⟨I,hI,hp⟩:=hR U (fun H=>hterm (by simp [H]))
  obtain ⟨hm,hxU⟩:=sectorNorm_mask_support M x (S\U) (fun H=>hterm (by simp [H]))
  have hxc:=hx (S\U) hxU
  rw [hp] at hxc hm
  have hS:subsetSingles S=M:=by
    have H:=Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hU)
    rw [←H,hp,subsetSingles_union_paired _ _ (hp ▸ Finset.disjoint_sdiff),hm]
  have hsc:S.card=2*(c+a):=by
    have H:=Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s:=U) (t:=S))
    rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hU),hp,pairCoords_card,hI,hxc] at H
    omega
  have hfull:=sectorFull_card S
  rw [hS,hcard,hsc] at hfull
  have hUsed:=sectorUsed_card M (by rw [←hS]; exact sectorSingle_valid S)
  have hMn:2*d≤n:=by
    have H:=Finset.card_le_univ (sectorUsedPlanes M)
    rw [hUsed,hcard,Fintype.card_fin] at H
    exact H
  have hfree:=Finset.card_le_card (sectorFull_free S)
  rw [hS,sectorFree_card M (by rw [←hS]; exact sectorSingle_valid S),hcard] at hfree
  omega

theorem rigidityIndex_wedge_bound (c a b d:ℕ) (hn:n=c+a+b) (hd:d≤a) (hb:d≤b) (hd0:0<d)
    (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport a x)
    (hs:sectorSinglesDegree d x) (L:ℝ) (hL0:0≤L)
    (hL:∀ i h:Fin n,i≠h→sectorNormSq (((Finset.univ:Finset (Fin n)).erase i).erase h) c (fun I=>R (pairCoords I))≤L):
    ‖wedgeFock R x‖^2≤yang c (a-d) (b-d)*L*‖x‖^2:=by
  rw [sectorNorm_partition (wedgeFock R x),sectorNorm_partition x,Finset.mul_sum]
  simp_rw [subsetWedge_sector _ _ _ (fun U h=>by obtain ⟨I,_,he⟩:=hR U h; exact ⟨I,he⟩)]
  apply Finset.sum_le_sum
  intro M hM
  by_cases hz:subsetSector M x=0
  · rw [hz,wedgeFock_zero_right,norm_zero]
    norm_num
  have H:∃ U,subsetSector M x U≠0:=by
    by_contra! H
    apply hz
    ext U
    exact H U
  obtain ⟨U,hU⟩:=H
  obtain ⟨hMU,hxU⟩:=sectorNorm_mask_support M x U hU
  have hvalid:∀ j∈M,subsetMate j∉M:=by rw [←hMU]; exact sectorSingle_valid _
  have hc:M.card=2*d:=by rw [←hMU,hs _ hxU]
  have H:=rigidityMask_exact_bound c a b d hn hd hb R x hR hx M hvalid hc
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rigidityAvoid_uniform c R M d hd0 hvalid hc L hL) (yang_pos _ _ _).le) (sq_nonneg _))

end YangEvenCuts
