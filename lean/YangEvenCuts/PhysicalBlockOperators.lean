import YangEvenCuts.BlockFockTensor
import YangEvenCuts.TwoCopyExchangeCoordinates
import YangEvenCuts.ExchangeShuffleSign

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def blockIdentify (d:ℕ) : CopyFock (Fin d) →ₗ[ℂ] Reused.Fk (Fin (d+d)) where
  toFun x := WithLp.toLp 2 (fun S=>x (blockLeft S,blockRight S))
  map_add' x y := by ext S; rfl
  map_smul' c x := by ext S; rfl

theorem blockIdentify_apply (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    blockIdentify d x (blockUnion S T)=x (S,T) := by
  change x (blockLeft (blockUnion S T),blockRight (blockUnion S T))=_
  rw [blockLeft_union,blockRight_union]

theorem blockIdentify_injective (d:ℕ) : Function.Injective (blockIdentify d) := by
  intro x y h
  ext P
  have he:=congrArg (fun z:Reused.Fk (Fin (d+d))=>z (blockUnion P.1 P.2)) h
  simpa only [blockIdentify_apply] using he

theorem blockIdentify_inner (x y:CopyFock (Fin d)) :
    Inner.inner ℂ (blockIdentify d x) (blockIdentify d y)=Inner.inner ℂ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Fintype.sum_equiv (blockSetEquiv d d) _ _ (fun S=>rfl)

theorem blockUnion_insert_left (S T:Finset (Fin d)) (i:Fin d) :
    insert (Fin.castAdd d i) (blockUnion S T)=blockUnion (insert i S) T := by
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [Finset.mem_insert,blockUnion_mem_left,Fin.castAdd_inj]
  · intro j
    simp only [Finset.mem_insert,blockUnion_mem_right,show Fin.natAdd d j≠Fin.castAdd d i from (castAdd_ne_natAdd i j).symm,false_or]

theorem blockUnion_insert_right (S T:Finset (Fin d)) (i:Fin d) :
    insert (Fin.natAdd d i) (blockUnion S T)=blockUnion S (insert i T) := by
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [Finset.mem_insert,blockUnion_mem_left,castAdd_ne_natAdd,false_or]
  · intro j
    simp only [Finset.mem_insert,blockUnion_mem_right,Fin.natAdd_inj]

theorem blockUnion_erase_left (S T:Finset (Fin d)) (i:Fin d) :
    (blockUnion S T).erase (Fin.castAdd d i)=blockUnion (S.erase i) T := by
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [Finset.mem_erase,blockUnion_mem_left]
    rw [ne_eq,Fin.castAdd_inj]
  · intro j
    simp only [Finset.mem_erase,blockUnion_mem_right]
    exact and_iff_right (castAdd_ne_natAdd i j).symm

theorem blockUnion_erase_right (S T:Finset (Fin d)) (i:Fin d) :
    (blockUnion S T).erase (Fin.natAdd d i)=blockUnion S (T.erase i) := by
  ext a
  refine Fin.addCases ?_ ?_ a
  · intro j
    simp only [Finset.mem_erase,blockUnion_mem_left]
    exact and_iff_right (castAdd_ne_natAdd j i)
  · intro j
    simp only [Finset.mem_erase,blockUnion_mem_right]
    rw [ne_eq,Fin.natAdd_inj]

theorem sg_block_left (S T:Finset (Fin d)) (i:Fin d) :
    Reused.sg (Fin.castAdd d i) (blockUnion S T)=Reused.sg i S := by
  have he:=shuffleSign_blockUnion ({i}:Finset (Fin d)) S (J:=∅) (L:=T)
  have hsingle:blockUnion ({i}:Finset (Fin d)) (∅:Finset (Fin d))={Fin.castAdd d i}:=by
    simp [blockUnion]
  rw [hsingle] at he
  simp only [shuffleSign_prod_sg,Finset.prod_singleton,Finset.prod_empty,Finset.card_empty,
    zero_mul,pow_zero,mul_one] at he
  exact he

theorem sg_block_right (S T:Finset (Fin d)) (i:Fin d) :
    Reused.sg (Fin.natAdd d i) (blockUnion S T)=(-1:ℂ)^S.card*Reused.sg i T := by
  have he:=shuffleSign_blockUnion (∅:Finset (Fin d)) S (J:={i}) (L:=T)
  have hsingle:blockUnion (∅:Finset (Fin d)) ({i}:Finset (Fin d))={Fin.natAdd d i}:=by
    simp [blockUnion]
  rw [hsingle] at he
  simp only [shuffleSign_prod_sg,Finset.prod_singleton,Finset.prod_empty,Finset.card_singleton,
    one_mul] at he
  rw [mul_comm] at he
  exact he

/-- The physical generator for the transfer e_i ↦ -e'_i is minus the
second creation operator times the first annihilation operator. -/
noncomputable def physicalTransfer (i:Fin d) : Reused.Fk (Fin (d+d)) →ₗ[ℂ] Reused.Fk (Fin (d+d)) :=
  -(Reused.cre (Fin.natAdd d i)*Reused.ann (Fin.castAdd d i))

theorem physicalTransfer_star (i:Fin d) :
    star (physicalTransfer i)=-(Reused.cre (Fin.castAdd d i)*Reused.ann (Fin.natAdd d i)) := by
  unfold physicalTransfer
  simp only [star_neg,star_mul,← Reused.star_ann,star_star]

theorem physicalTransfer_apply (i:Fin d) (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    physicalTransfer i (blockIdentify d x) (blockUnion S T)=
      (-1:ℂ)^(S.card+1)*copyTransfer i x (S,T) := by
  rw [physicalTransfer,LinearMap.neg_apply,PiLp.neg_apply,mul_apply_eq_comp,Reused.cre_apply,
    copyTransfer_apply]
  simp only [blockUnion_mem_right]
  by_cases ht:i∈T
  · rw [if_pos ht,blockUnion_erase_right,sg_block_right,Reused.ann_apply]
    simp only [blockUnion_mem_left]
    by_cases hs:i∈S
    · simp [hs]
    · rw [if_neg hs,blockUnion_insert_left,sg_block_left,blockIdentify_apply]
      simp [hs,ht,pow_succ]
      ring
  · simp [ht]

theorem physicalTransfer_star_apply (i:Fin d) (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    star (physicalTransfer i) (blockIdentify d x) (blockUnion S T)=
      (-1:ℂ)^S.card*(star (copyTransfer i)) x (S,T) := by
  rw [physicalTransfer_star,LinearMap.neg_apply,PiLp.neg_apply,mul_apply_eq_comp,Reused.cre_apply,
    ]
  simp only [blockUnion_mem_left]
  by_cases hs:i∈S
  · rw [if_pos hs,blockUnion_erase_left,sg_block_left,Reused.ann_apply]
    simp only [blockUnion_mem_right]
    by_cases ht:i∈T
    · simp [hs,ht,copyTransfer_star_apply]
    · rw [if_neg ht,blockUnion_insert_right,sg_block_right,blockIdentify_apply,copyTransfer_star_apply]
      have hc: S.card=(S.erase i).card+1:=by rw [Finset.card_erase_of_mem hs]; have :=Finset.card_pos.mpr ⟨i,hs⟩; omega
      simp only [hs,ht,not_false_eq_true,and_self,if_true]
      rw [hc,pow_succ]
      ring
  · simp [hs,copyTransfer_star_apply]

end
end YangEvenCuts
