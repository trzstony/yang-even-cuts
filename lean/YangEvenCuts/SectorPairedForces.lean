import YangEvenCuts.SectorPairedStrict
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
variable {n:ℕ}

theorem sector_paired_equality_forces_paired (r s t:ℕ) (hn:n=r+s+t) (hr:0<r)
    (x y:PlaneFock n) (hxn:0<‖x‖)
    (hx:∀ U,x U≠0→∃ I:Finset (Fin n),I.card=r∧U=pairCoords I)
    (hy:∀ U,y U≠0→U.card=2*s)
    (he:‖wedgeFock x y‖^2=yang r s t*‖x‖^2*‖y‖^2):
    ∀ U,y U≠0→∃ I:Finset (Fin n),I.card=s∧U=pairCoords I:=by
  classical
  intro U hyU
  by_cases hm:subsetSingles U=∅
  · refine ⟨sectorFullPlanes U,?_,?_⟩
    · have H:=sectorFull_card U
      rw [hm,Finset.card_empty,zero_add,hy U hyU] at H
      omega
    · have H:=sectorFull_singles_union U
      rw [hm,Finset.empty_union] at H
      exact H.symm
  · let M:=subsetSingles U
    have hMn:M.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hm
    have hY:0<‖subsetSector M y‖:=by
      apply norm_pos_iff.mpr
      intro H
      have h:=congrArg (fun z:PlaneFock n=>z U) H
      rw [subsetSector_apply,if_pos rfl] at h
      exact hyU h
    have hstrict:=sectorBlock_mask_strict r s t hn x y hx hy M hr hMn hxn hY
    have HS:∑ M:Finset (Fin (2*n)),‖wedgeFock x (subsetSector M y)‖^2<
        ∑ M:Finset (Fin (2*n)),yang r s t*‖x‖^2*‖subsetSector M y‖^2:=by
      apply Finset.sum_lt_sum
      · intro M _
        exact sectorBlock_mask_bound r s t hn x y hx hy M
      · exact ⟨M,Finset.mem_univ _,hstrict⟩
    rw [←Finset.mul_sum,←sectorNorm_partition] at HS
    simp_rw [←subsetWedge_sector _ _ _ (fun U h=>by obtain ⟨I,_,he⟩:=hx U h; exact ⟨I,he⟩)] at HS
    rw [←sectorNorm_partition,he] at HS
    exact False.elim (lt_irrefl _ HS)

end YangEvenCuts
