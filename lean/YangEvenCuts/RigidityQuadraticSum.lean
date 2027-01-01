import YangEvenCuts.RigidityQuadraticCost
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityIndex_wedge (j c:ℕ) (R x:PlaneFock n) (hR:sectorPairedSupport c R):
    rigidityIndex j (wedgeFock R x)=wedgeFock R (rigidityIndex j x):=by
  ext S
  rw [rigidityIndex_apply,wedgeFock_apply,wedgeFock_apply]
  split_ifs with hS
  · apply Finset.sum_congr rfl
    intro U hU
    apply Finset.sum_congr rfl
    intro V hV
    by_cases h:R U=0
    · simp [h]
    obtain ⟨I,_,rfl⟩:=hR _ h
    unfold wedgeKernel
    split_ifs with hd
    · rw [rigidityIndex_apply,if_pos (by rw [←hd.2,subsetSingles_union_paired _ _ hd.1] at hS; exact hS)]
    · simp
  · symm
    apply Finset.sum_eq_zero
    intro U hU
    apply Finset.sum_eq_zero
    intro V hV
    by_cases h:R U=0
    · simp [h]
    obtain ⟨I,_,rfl⟩:=hR _ h
    unfold wedgeKernel
    split_ifs with hd
    · rw [rigidityIndex_apply,if_neg (fun H=>hS (by rw [←hd.2,subsetSingles_union_paired _ _ hd.1]; exact H))]
      simp
    · simp

theorem rigidityWedge_grade (c a:ℕ) (R x:PlaneFock n) (hR:sectorGradeSupport c R) (hx:sectorGradeSupport a x):
    sectorGradeSupport (c+a) (wedgeFock R x):=by
  intro S hS
  rw [sector_wedgeFock_powerset] at hS
  have H:∃ U∈S.powerset,shuffleSign U (S\U)*R U*x (S\U)≠0:=by
    by_contra! HH
    rw [Finset.sum_eq_zero HH] at hS
    exact hS rfl
  obtain ⟨U,hU,hne⟩:=H
  have h1:=hR U (fun H=>hne (by simp [H]))
  have h2:=hx (S\U) (fun H=>hne (by simp [H]))
  have HH:=Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s:=U) (t:=S))
  rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hU),h1,h2] at HH
  omega

theorem rigidityIndex0_offpaired (x:PlaneFock n) (hx:∀ I:Finset (Fin n),x (pairCoords I)=0):
    rigidityIndex 0 x=0:=by
  ext S
  rw [rigidityIndex_apply]
  split_ifs with H
  · have h:(subsetSingles S)=∅:=Finset.card_eq_zero.mp (by simpa using H)
    have HH:=sectorFull_singles_union S
    rw [h,Finset.empty_union] at HH
    rw [←HH,hx]
    rfl
  · rfl

theorem rigidityQuadratic_wedge_sum (c a b:ℕ) (hn:n=c+a+b)
    (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport a x)
    (hoff:∀ I:Finset (Fin n),x (pairCoords I)=0)
    (L:ℝ) (hL0:0≤L)
    (hL:∀ i h:Fin n,i≠h→sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>R (pairCoords I))≤L):
    ‖wedgeFock R x‖^2≤yang c (a-1) (b-1)*L*‖x‖^2:=by
  rw [←rigidityIndex_norm_partition (c+a) _ (rigidityWedge_grade c a R x (sectorPairedSupport_grade c R hR) hx)]
  simp_rw [rigidityIndex_wedge _ c R x hR]
  have H:∑ j∈Finset.range (c+a+1),‖wedgeFock R (rigidityIndex j x)‖^2=
      ∑ j∈Finset.range (a+1),‖wedgeFock R (rigidityIndex j x)‖^2:=by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hnot
    rw [rigidityIndex_zero a j x hx (by have H:=Finset.mem_range.mp hj; have H':¬j<a+1:=fun h=>hnot (Finset.mem_range.mpr h); omega),wedgeFock_zero_right,norm_zero,zero_pow (by decide)]
  rw [H,←rigidityIndex_norm_partition a x hx,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h:j=0
  · rw [h,rigidityIndex0_offpaired x hoff,wedgeFock_zero_right,norm_zero]
    norm_num
  exact rigidityQuadratic_index c a b j hn (Nat.pos_of_ne_zero h) R _ hR (rigidityIndex_grade a j x hx) (rigidityIndex_singles j x) L hL0 hL

theorem rigidityQuadratic_wedge_improved (c a b:ℕ) (hn:n=c+a+b) (hc:0<c) (hca:a≤c) (hab:a≤b)
    (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport a x)
    (hoff:∀ I:Finset (Fin n),x (pairCoords I)=0)
    (L C:ℝ) (hL0:0≤L) (hC:0≤C)
    (hL:∀ i h:Fin n,i≠h→sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>R (pairCoords I))≤L)
    (h1:‖wedgeFock R (rigidityIndex 1 x)‖^2≤C*‖rigidityIndex 1 x‖^2)
    (HC:(3/4:ℝ)*yang c (a-1) (b-1)*L≤C):
    ‖wedgeFock R x‖^2≤C*‖x‖^2:=by
  rw [←rigidityIndex_norm_partition (c+a) _ (rigidityWedge_grade c a R x (sectorPairedSupport_grade c R hR) hx)]
  simp_rw [rigidityIndex_wedge _ c R x hR]
  have H:∑ j∈Finset.range (c+a+1),‖wedgeFock R (rigidityIndex j x)‖^2=
      ∑ j∈Finset.range (a+1),‖wedgeFock R (rigidityIndex j x)‖^2:=by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hnot
    rw [rigidityIndex_zero a j x hx (by have H:=Finset.mem_range.mp hj; have H':¬j<a+1:=fun h=>hnot (Finset.mem_range.mpr h); omega),wedgeFock_zero_right,norm_zero,zero_pow (by decide)]
  rw [H,←rigidityIndex_norm_partition a x hx,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h:j=0
  · rw [h,rigidityIndex0_offpaired x hoff,wedgeFock_zero_right,norm_zero]
    norm_num
  by_cases h':j=1
  · rwa [h']
  have H:=rigidityQuadratic_index_improved c a b j hn hc hca hab (by omega) R _ hR (rigidityIndex_grade a j x hx) (rigidityIndex_singles j x) L hL0 hL
  exact H.trans (mul_le_mul_of_nonneg_right HC (sq_nonneg _))

end YangEvenCuts
