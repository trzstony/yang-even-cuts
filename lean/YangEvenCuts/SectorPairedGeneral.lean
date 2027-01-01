import YangEvenCuts.SectorBlockNorm
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}

theorem sector_yang_decrement_mono (r b c:ℕ):
    yang r b c≤yang r (b+1) (c+1):=by
  have H:yang r b c/yang r (b+1) (c+1)≤1:=by
    by_cases h:b≤c
    · exact (sector_yang_decrement_bound r b c h).trans (sub_le_self _ (by positivity))
    · rw [yang_swap₂₃ r b c,yang_swap₂₃ r (b+1) (c+1)]
      exact (sector_yang_decrement_bound r c b (by omega)).trans (sub_le_self _ (by positivity))
  exact (div_le_one (yang_pos _ _ _)).mp H

theorem sector_yang_decrement_many (r b c k:ℕ):
    yang r b c≤yang r (b+k) (c+k):=by
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (sector_yang_decrement_mono r (b+k) (c+k))

theorem sectorNorm_partition (x:PlaneFock n):
    ‖x‖^2=∑ M:Finset (Fin (2*n)),‖subsetSector M x‖^2:=by
  classical
  simp only [EuclideanSpace.norm_sq_eq,subsetSector_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_eq_single (subsetSingles S)]
  · simp
  · intro M hM hne
    simp [Ne.symm hne]
  · simp

theorem sectorNorm_mask_support (M:Finset (Fin (2*n))) (y:PlaneFock n) (S:Finset (Fin (2*n)))
    (h:subsetSector M y S≠0):
    subsetSingles S=M ∧ y S≠0:=by
  rw [subsetSector_apply] at h
  split_ifs at h with H
  · exact ⟨H,h⟩
  · exact False.elim (h rfl)

theorem sectorBlock_mask_bound (r s t:ℕ) (hn:n=r+s+t) (x y:PlaneFock n)
    (hx:∀ U,x U≠0→∃ I:Finset (Fin n),I.card=r∧U=pairCoords I)
    (hy:∀ U,y U≠0→U.card=2*s) (M:Finset (Fin (2*n))):
    ‖wedgeFock x (subsetSector M y)‖^2≤yang r s t*‖x‖^2*‖subsetSector M y‖^2:=by
  let Y:=subsetSector M y
  by_cases ho:wedgeFock x Y=0
  · rw [ho,norm_zero,zero_pow (by decide)]
    positivity [yang_pos r s t]
  have hS:∃ S,wedgeFock x Y S≠0:=by
    by_contra! h
    exact ho (by ext S; exact h S)
  obtain ⟨S,hS⟩:=hS
  rw [sector_wedgeFock_powerset] at hS
  have H:∃ I∈S.powerset,shuffleSign I (S\I)*x I*Y (S\I)≠0:=by
    by_contra! H
    rw [Finset.sum_eq_zero H] at hS
    exact hS rfl
  obtain ⟨U,hU,hne⟩:=H
  have hxU:x U≠0:=fun h=>hne (by simp [h])
  have hyU:Y (S\U)≠0:=fun h=>hne (by simp [h])
  obtain ⟨I,hi,he⟩:=hx U hxU
  obtain ⟨hm,hy0⟩:=sectorNorm_mask_support M y (S\U) hyU
  have hM:∀ j∈M,subsetMate j∉M:=by rw [←hm]; exact sectorSingle_valid _
  let a:ℕ:=(sectorFullPlanes (S\U)).card
  have hyc:(S\U).card=2*s:=hy _ hy0
  have Hc:=sectorFull_card (S\U)
  rw [hm,hyc] at Hc
  have hMa:M.card+2*a=2*s:=Hc.symm
  let k:=s-a
  have hk:k≤s:=by unfold k; omega
  have hmcard:M.card=2*k:=by unfold k; omega
  have hsa:s=a+k:=by unfold k; omega
  have hsub:U⊆S:=Finset.mem_powerset.mp hU
  have hUnion:U∪(S\U)=S:=Finset.union_sdiff_of_subset hsub
  have hd:Disjoint U (S\U):=Finset.disjoint_sdiff
  have hSc:S.card=2*(r+s):=by
    have HH:=Finset.card_union_of_disjoint hd
    rw [hUnion,hyc,he,pairCoords_card,hi] at HH
    omega
  have hSM:subsetSingles S=M:=by rw [←hUnion,he,subsetSingles_union_paired _ _ (he ▸ hd)]; simpa only [he] using hm
  have hfullc:(sectorFullPlanes S).card=r+a:=by
    have HH:=sectorFull_card S
    rw [hSM,hSc,hmcard] at HH
    omega
  have hfreec:(sectorFreePlanes M).card=n-M.card:=sectorFree_card M hM
  have hbnd:r+a≤n-M.card:=by
    have HH:=Finset.card_le_card (sectorFull_free S)
    rw [hSM,hfullc,hfreec] at HH
    exact HH
  have hMn:M.card≤n:=by rw [←sectorUsed_card M hM]; simpa using (Finset.card_le_univ (sectorUsedPlanes M))
  have hkt:k≤t:=by omega
  have hN:(sectorFreePlanes M).card=r+a+(t-k):=by omega
  have hyn:∀ U,Y U≠0→subsetSingles U=M ∧ U.card=M.card+2*a:=by
    intro V hV
    obtain ⟨hm',hy'⟩:=sectorNorm_mask_support M y V hV
    exact ⟨hm',by rw [hy _ hy',←hMa]⟩
  have hb:=sectorBlock_bound M r a (t-k) x Y hM hN hx hyn
  have hdec:yang r a (t-k)≤yang r s t:=by
    have HH:=sector_yang_decrement_many r a (t-k) k
    rwa [←hsa,Nat.sub_add_cancel hkt] at HH
  have hxres:=sectorPaired_restriction_norm M r x
  refine hb.trans ?_
  have hnn:=sectorNormSq_nonneg (sectorFreePlanes M) r (fun I=>x (pairCoords I))
  exact mul_le_mul_of_nonneg_right (mul_le_mul hdec hxres hnn (yang_pos _ _ _).le) (sq_nonneg _)

theorem sector_paired_arbitrary (r s t:ℕ) (hn:n=r+s+t) (x y:PlaneFock n)
    (hx:∀ U,x U≠0→∃ I:Finset (Fin n),I.card=r∧U=pairCoords I)
    (hy:∀ U,y U≠0→U.card=2*s):
    ‖wedgeFock x y‖^2≤yang r s t*‖x‖^2*‖y‖^2:=by
  rw [sectorNorm_partition (wedgeFock x y),sectorNorm_partition y,Finset.mul_sum]
  simp_rw [subsetWedge_sector _ _ _ (fun U h=>by obtain ⟨I,_,he⟩:=hx U h; exact ⟨I,he⟩)]
  apply Finset.sum_le_sum
  intro M hM
  exact sectorBlock_mask_bound r s t hn x y hx hy M

end YangEvenCuts
