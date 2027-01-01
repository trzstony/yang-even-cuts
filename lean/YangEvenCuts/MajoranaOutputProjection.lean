import YangEvenCuts.MajoranaMixing

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def firstOutputSlice (z:Reused.Fk (Fin (d+d))) (T:Finset (Fin d)) : Reused.Fk (Fin d) :=
  WithLp.toLp 2 (fun S=>z (blockUnion S T))

theorem firstOutputSlice_ann_left (z:Reused.Fk (Fin (d+d))) (T:Finset (Fin d)) (i:Fin d) :
    firstOutputSlice (Reused.ann (Fin.castAdd d i) z) T=Reused.ann i (firstOutputSlice z T) := by
  ext S
  change Reused.ann (Fin.castAdd d i) z (blockUnion S T)=_
  simp only [Reused.ann_apply,blockUnion_mem_left]
  by_cases h:i∈S
  · simp [h]
  · rw [if_neg h,if_neg h,blockUnion_insert_left,sg_block_left]
    rfl

theorem firstOutputSlice_cre_left (z:Reused.Fk (Fin (d+d))) (T:Finset (Fin d)) (i:Fin d) :
    firstOutputSlice (Reused.cre (Fin.castAdd d i) z) T=Reused.cre i (firstOutputSlice z T) := by
  ext S
  change Reused.cre (Fin.castAdd d i) z (blockUnion S T)=_
  simp only [Reused.cre_apply,blockUnion_mem_left]
  by_cases h:i∈S
  · rw [if_pos h,if_pos h,blockUnion_erase_left,sg_block_left]
    rfl
  · simp [h]

noncomputable def firstOutputSliceLinear (T:Finset (Fin d)) :
    Reused.Fk (Fin (d+d)) →ₗ[ℂ] Reused.Fk (Fin d) where
  toFun z:=firstOutputSlice z T
  map_add' x y:=by ext S; rfl
  map_smul' a x:=by ext S; rfl

theorem firstOutputSlice_majorana_left (z:Reused.Fk (Fin (d+d))) (T:Finset (Fin d)) (j:Fin (d+d)) :
    firstOutputSlice (majorana (d+d) (doubledLabelLeft j) z) T=majorana d j (firstOutputSlice z T) := by
  change firstOutputSliceLinear T (majorana (d+d) (doubledLabelLeft j) z)=_
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [doubledLabelLeft,Fin.addCases_left,majorana_left,majoranaPlus,Reused.star_ann,LinearMap.add_apply,map_add]
    change firstOutputSlice (Reused.cre (Fin.castAdd d k) z) T + firstOutputSlice (Reused.ann (Fin.castAdd d k) z) T=_
    rw [firstOutputSlice_cre_left,firstOutputSlice_ann_left]
  · intro k
    simp only [doubledLabelLeft,Fin.addCases_right,majorana_right,majoranaMinus,Reused.star_ann,
      LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub]
    change Complex.I • (firstOutputSlice (Reused.cre (Fin.castAdd d k) z) T - firstOutputSlice (Reused.ann (Fin.castAdd d k) z) T)=_
    rw [firstOutputSlice_cre_left,firstOutputSlice_ann_left]

theorem firstOutputSlice_word (z:Reused.Fk (Fin (d+d))) (T:Finset (Fin d)) (L:List (Fin (d+d))) :
    firstOutputSlice (majoranaLeftWord L z) T=majoranaWord L (firstOutputSlice z T) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change firstOutputSlice (majorana (d+d) (doubledLabelLeft j) (majoranaLeftWord L z)) T=_
    rw [firstOutputSlice_majorana_left,ih]; rfl

theorem firstOutputSlice_inner_sum (z w:Reused.Fk (Fin (d+d))) :
    ⟪z,w⟫_ℂ=∑ T:Finset (Fin d),⟪firstOutputSlice z T,firstOutputSlice w T⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  calc
    _ = ∑ P:Finset (Fin d)×Finset (Fin d), w (blockUnion P.1 P.2)*star (z (blockUnion P.1 P.2)) :=
      Fintype.sum_equiv (blockSetEquiv d d) _ _ (fun S=>by rw [show (blockUnion (blockSetEquiv d d S).1 (blockSetEquiv d d S).2)=S from blockUnion_split S]; rfl)
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_comm]; rfl

/-- Born probability of the rank-one projection onto f in the first block,
    with the second block ignored. No assumption on the total vector z. -/
noncomputable def firstOutputProbability (f:Reused.Fk (Fin d)) (z:Reused.Fk (Fin (d+d))) : ℝ :=
  ∑ T:Finset (Fin d),‖⟪f,firstOutputSlice z T⟫_ℂ‖^2

theorem firstOutputProbability_majorana (f:Reused.Fk (Fin d)) (z:Reused.Fk (Fin (d+d))) :
    (firstOutputProbability f z:ℂ) =
      ((2:ℂ)^d)⁻¹ * ∑ S:Finset (Fin (d+d)),star ⟪f,majoranaMonomial S f⟫_ℂ *
        ⟪z,majoranaLeftWord (S.sort (·≤·)) z⟫_ℂ := by
  unfold firstOutputProbability
  push_cast
  simp only [majoranaProjector_overlap,← Finset.mul_sum]
  rw [Finset.sum_comm]
  apply congrArg (fun t:ℂ=>((2:ℂ)^d)⁻¹*t)
  apply Finset.sum_congr rfl
  intro S _
  rw [firstOutputSlice_inner_sum,← Finset.mul_sum]
  simp only [firstOutputSlice_word,majoranaMonomial]

set_option maxHeartbeats 1000000 in
theorem firstOutputProbability_rotation (f x y:Reused.Fk (Fin d)) (θ:ℝ) :
    (firstOutputProbability f (majoranaRotation d θ (blockTensor x y)):ℂ)=
      ((2:ℂ)^d)⁻¹ * ∑ S:Finset (Fin (d+d)),star ⟪f,majoranaMonomial S f⟫_ℂ *
        ⟪blockTensor x y,majoranaMixedWord (Real.cos θ:ℂ) (Real.sin θ:ℂ) (S.sort (·≤·)) (blockTensor x y)⟫_ℂ := by
  rw [firstOutputProbability_majorana]
  apply congrArg (fun t:ℂ=>((2:ℂ)^d)⁻¹*t)
  apply Finset.sum_congr rfl
  intro S _
  apply congrArg (fun t:ℂ=>star ⟪f,majoranaMonomial S f⟫_ℂ*t)
  let A:=majoranaRotation d θ
  let X:=blockTensor x y
  let W:=majoranaLeftWord (S.sort (·≤·))
  change ⟪A X,W (A X)⟫_ℂ=_
  calc
    _ = ⟪X,star A (W (A X))⟫_ℂ := by rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    _ = ⟪X,(star A*W*A) X⟫_ℂ:=by rw [mul_apply_eq_comp,mul_apply_eq_comp]
    _ = _:=by rw [show star A*W*A=_ from majoranaRotation_word_pullback θ (S.sort (·≤·))]

end
end YangEvenCuts
