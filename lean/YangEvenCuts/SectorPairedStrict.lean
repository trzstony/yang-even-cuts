import YangEvenCuts.SectorPairedGeneral
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n:ℕ}
theorem sector_yang_decrement_strict (r b c:ℕ) (hr:0<r):yang r b c<yang r (b+1) (c+1):=by
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have H:yang r b c/yang r (b+1) (c+1)<1:=by
    by_cases hc:b≤c
    · exact (sector_yang_decrement_bound r b c hc).trans_lt (sub_lt_self _ (by positivity))
    · rw [yang_swap₂₃ r b c,yang_swap₂₃ r (b+1) (c+1)]
      exact (sector_yang_decrement_bound r c b (by omega)).trans_lt (sub_lt_self _ (by positivity))
  exact (div_lt_one (yang_pos _ _ _)).mp H

theorem sectorBlock_mask_strict (r s t:ℕ) (hn:n=r+s+t) (x y:PlaneFock n)
    (hx:∀ U,x U≠0→∃ I:Finset (Fin n),I.card=r∧U=pairCoords I)
    (hy:∀ U,y U≠0→U.card=2*s) (M:Finset (Fin (2*n)))
    (hr:0<r) (hMne:M.Nonempty) (hxn:0<‖x‖) (hyn:0<‖subsetSector M y‖):
    ‖wedgeFock x (subsetSector M y)‖^2<yang r s t*‖x‖^2*‖subsetSector M y‖^2:=by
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
  have hkpos:0<k:=by
    have hMp:=Finset.card_pos.mpr hMne
    omega
  obtain ⟨k',hk'⟩:=Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  have hdec:yang r a (t-k)<yang r s t:=by
    rw [hk']
    have HH:=sector_yang_decrement_many r a (t-(k'+1)) k'
    have hlt:=sector_yang_decrement_strict r (a+k') (t-(k'+1)+k') hr
    have HHH:=HH.trans_lt hlt
    rw [show a+k'+1=s by omega,show t-(k'+1)+k'+1=t by omega] at HHH
    exact HHH
  have hxres:=sectorPaired_restriction_norm M r x
  refine hb.trans_lt ?_
  have hnn:=sectorNormSq_nonneg (sectorFreePlanes M) r (fun I=>x (pairCoords I))
  have H:yang r a (t-k)*sectorNormSq (sectorFreePlanes M) r (fun I=>x (pairCoords I))<
      yang r s t*‖x‖^2:=by
    calc
      _≤yang r a (t-k)*‖x‖^2:=mul_le_mul_of_nonneg_left hxres (yang_pos _ _ _).le
      _<_:=mul_lt_mul_of_pos_right hdec (by positivity)
  exact mul_lt_mul_of_pos_right H (by change 0<‖subsetSector M y‖^2; positivity)


end YangEvenCuts
