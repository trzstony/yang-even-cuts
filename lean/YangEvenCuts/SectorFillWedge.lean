import YangEvenCuts.SectorFillNorm
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem sectorPairSubsetFull (I:Finset (Fin n)) (S:Finset (Fin (2*n))):
    pairCoords I⊆S↔I⊆sectorFullPlanes S:=by
  constructor
  · intro h i hi
    rw [sectorFull_mem]
    exact ⟨h ((coord_mem false i _).mpr hi),h ((coord_mem true i _).mpr hi)⟩
  · intro h z hz
    exact sectorFull_pair_subset S (by
      obtain ⟨b,i,rfl⟩:=inverseCoord_surj z
      exact (coord_mem b i _).mpr (h ((coord_mem b i _).mp hz)))

theorem sectorFull_complement (S:Finset (Fin (2*n))):
    S\pairCoords (sectorFullPlanes S)=subsetSingles S:=by
  have H:=sectorFull_singles_union S
  have hd:=sectorFull_disjoint_singles S
  ext k
  simp only [Finset.mem_sdiff]
  have hU:k∈subsetSingles S∨k∈pairCoords (sectorFullPlanes S)↔k∈S:=by rw [←Finset.mem_union,H]
  have hD:¬(k∈subsetSingles S∧k∈pairCoords (sectorFullPlanes S)):=fun H=>Finset.disjoint_left.mp hd H.1 H.2
  tauto

theorem sectorFull_of_pure_rem (I:Finset (Fin n)) (S:Finset (Fin (2*n))) (hI:pairCoords I⊆S)
    (hp:∀ k∈S\pairCoords I,subsetMate k∉S\pairCoords I):
    I=sectorFullPlanes S:=by
  apply Finset.Subset.antisymm ((sectorPairSubsetFull I S).mp hI)
  intro i hi
  by_contra H
  obtain ⟨h0,h1⟩:=(sectorFull_mem S i).mp hi
  have h0':coord false i∈S\pairCoords I:=Finset.mem_sdiff.mpr ⟨h0,fun h=>H ((coord_mem false i I).mp h)⟩
  have h1':coord true i∈S\pairCoords I:=Finset.mem_sdiff.mpr ⟨h1,fun h=>H ((coord_mem true i I).mp h)⟩
  exact hp _ h0' (by rw [subsetMate_coord]; exact h1')

noncomputable def sectorExp (a:ℝ):PlaneFock n:=inversePairedExponential (fun _=>a)

theorem sectorExp_coeff (a:ℝ) (I:Finset (Fin n)):
    sectorExp a (pairCoords I)=(a:ℂ)^I.card:=by unfold sectorExp; rw [inversePairedExponential_coeff]; simp

theorem sectorExp_zero (a:ℝ) (S:Finset (Fin (2*n))) (h:∀ I:Finset (Fin n),pairCoords I≠S):
    sectorExp a S=0:=inversePairedExponential_zero _ S h

theorem sectorExp_even (a:ℝ):IsEvenFock (sectorExp (n:=n) a):=by
  intro S hS
  apply sectorExp_zero
  intro I H
  apply hS
  rw [←H,pairCoords_card]
  exact ⟨I.card,by omega⟩

theorem sectorExp_wedge_pure (a:ℝ) (u:PlaneFock n) (j:ℕ) (hu:sectorPure j u) (S:Finset (Fin (2*n))):
    wedgeFock (sectorExp a) u S=(a:ℂ)^(sectorFullPlanes S).card*u (subsetSingles S):=by
  classical
  rw [sector_wedgeFock_powerset]
  rw [Finset.sum_eq_single (pairCoords (sectorFullPlanes S))]
  · rw [inversePlaneSign _ _ Finset.disjoint_sdiff,one_mul,sectorExp_coeff,sectorFull_complement]
  · intro U hU hne
    by_contra hh
    have hExp:sectorExp a U≠0:=fun H=>hh (by simp [H])
    have hu':u (S\U)≠0:=fun H=>hh (by simp [H])
    have hpair:∃ I:Finset (Fin n),pairCoords I=U:=by
      by_contra! H
      exact hExp (sectorExp_zero a U H)
    obtain ⟨I,rfl⟩:=hpair
    have HI:=sectorFull_of_pure_rem I S (Finset.mem_powerset.mp hU) (hu _ hu').2
    exact hne (congrArg pairCoords HI)
  · intro H
    exact False.elim (H (Finset.mem_powerset.mpr (sectorFull_pair_subset S)))

theorem sectorExp_mul_coeff (a b:ℝ) (K:Finset (Fin n)):
    wedgeFock (sectorExp a) (sectorExp b) (pairCoords K)=((a+b:ℝ):ℂ)^K.card:=by
  classical
  rw [sector_wedgeFock_powerset]
  let S:=pairCoords K
  let A:=K.powerset.image pairCoords
  have hA:A⊆S.powerset:=by
    intro U hU
    obtain ⟨I,hI,rfl⟩:=Finset.mem_image.mp hU
    apply Finset.mem_powerset.mpr
    intro v hv
    obtain ⟨b',i,rfl⟩:=inverseCoord_surj v
    exact (coord_mem b' i K).mpr ((Finset.mem_powerset.mp hI) ((coord_mem b' i I).mp hv))
  change (∑ U∈S.powerset,shuffleSign U (S\U)*sectorExp a U*sectorExp b (S\U))=_
  have H:(∑ U∈S.powerset,shuffleSign U (S\U)*sectorExp a U*sectorExp b (S\U))=
      ∑ U∈A,shuffleSign U (S\U)*sectorExp a U*sectorExp b (S\U):=by
    symm
    apply Finset.sum_subset hA
    intro U hU hnot
    have H:sectorExp a U=0:=by
      apply sectorExp_zero
      intro I hI
      apply hnot
      refine Finset.mem_image.mpr ⟨I,Finset.mem_powerset.mpr ?_,hI⟩
      have hsub:pairCoords I⊆pairCoords K:=hI ▸ (Finset.mem_powerset.mp hU)
      intro i hi
      exact (even_mem_pairCoords.mp (hsub (even_mem_pairCoords.mpr hi)))
    simp [H]
  rw [H]
  unfold A
  rw [Finset.sum_image (fun I _ J _ h=>pairCoords_injective n h)]
  have Hsum:(∑ I∈K.powerset,shuffleSign (pairCoords I) (S\pairCoords I)*sectorExp a (pairCoords I)*sectorExp b (S\pairCoords I))=
      ∑ I∈K.powerset,(a:ℂ)^I.card*(b:ℂ)^(K.card-I.card):=by
    apply Finset.sum_congr rfl
    intro I hI
    have hi:=Finset.mem_powerset.mp hI
    have hs:S\pairCoords I=pairCoords (K\I):=by
      ext v
      obtain ⟨b',i,rfl⟩:=inverseCoord_surj v
      simp [S,coord_mem,Finset.mem_sdiff]
    rw [inversePlaneSign _ _ Finset.disjoint_sdiff,one_mul,sectorExp_coeff,hs,sectorExp_coeff,Finset.card_sdiff_of_subset hi]
  rw [Hsum,Complex.ofReal_add]
  -- Binomial theorem over finite subsets.
  rw [←Finset.prod_const (s:=K) (b:=(a:ℂ)+(b:ℂ)),Finset.prod_add]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hI)]

theorem sectorExp_mul (a b:ℝ):
    wedgeFock (sectorExp (n:=n) a) (sectorExp b)=sectorExp (a+b):=by
  ext S
  by_cases h:∃ K:Finset (Fin n),pairCoords K=S
  · obtain ⟨K,rfl⟩:=h
    rw [sectorExp_mul_coeff,sectorExp_coeff]
  · rw [sectorExp_zero _ _ (fun I H=>h ⟨I,H⟩),sector_wedgeFock_powerset]
    apply Finset.sum_eq_zero
    intro U hU
    by_contra H
    have hx:sectorExp a U≠0:=fun HH=>H (by simp [HH])
    have hy:sectorExp b (S\U)≠0:=fun HH=>H (by simp [HH])
    obtain ⟨I,hI⟩:∃ I:Finset (Fin n),pairCoords I=U:=by by_contra! HH; exact hx (sectorExp_zero _ _ HH)
    obtain ⟨J,hJ⟩:∃ J:Finset (Fin n),pairCoords J=S\U:=by by_contra! HH; exact hy (sectorExp_zero _ _ HH)
    apply h
    refine ⟨I∪J,?_⟩
    rw [pairCoords_union,hI,hJ,Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hU)]

end YangEvenCuts
