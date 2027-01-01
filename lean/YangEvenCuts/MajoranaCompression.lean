import YangEvenCuts.MajoranaRightParity

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def blockTensorLinear (y:Reused.Fk (Fin d)) :
    Reused.Fk (Fin d)→ₗ[ℂ]Reused.Fk (Fin (d+d)) where
  toFun x:=blockTensor x y
  map_add' x z:=by
    ext U
    rw [← blockUnion_split U]
    simp only [blockTensor_apply,PiLp.add_apply,add_mul]
  map_smul' a x:=blockTensor_smul_left' _ _ _

theorem firstOutputSlice_tensor (x y:Reused.Fk (Fin d)) (T:Finset (Fin d)) :
    firstOutputSlice (blockTensor x y) T=(y T) • x := by
  ext S
  change blockTensor x y (blockUnion S T)=_
  rw [blockTensor_apply,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem blockTensorLinear_adjoint (y:Reused.Fk (Fin d)) (z:Reused.Fk (Fin (d+d))) :
    (blockTensorLinear y).adjoint z=∑ T:Finset (Fin d),star (y T) • firstOutputSlice z T := by
  apply (ext_iff_inner_left ℂ).mpr
  intro x
  rw [LinearMap.adjoint_inner_right,firstOutputSlice_inner_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro T _
  change ⟪firstOutputSlice (blockTensor x y) T,firstOutputSlice z T⟫_ℂ=_
  rw [firstOutputSlice_tensor,inner_smul_left,inner_smul_right]
  rfl

/-- Compression against a freshly supplied copy y. -/
noncomputable def majoranaCompression (y:Reused.Fk (Fin d)) (θ:ℝ) : MajoranaOp d :=
  (blockTensorLinear y).adjoint.comp ((majoranaRotation d θ).comp (blockTensorLinear y))

theorem majoranaCompression_apply (y x:Reused.Fk (Fin d)) (θ:ℝ) :
    majoranaCompression y θ x=∑ T:Finset (Fin d),star (y T) • firstOutputSlice (majoranaRotation d θ (blockTensor x y)) T :=
  blockTensorLinear_adjoint _ _

theorem majoranaCompression_expectation (y x z:Reused.Fk (Fin d)) (θ:ℝ) :
    ⟪x,majoranaCompression y θ z⟫_ℂ=⟪blockTensor x y,majoranaRotation d θ (blockTensor z y)⟫_ℂ := by
  unfold majoranaCompression
  rw [LinearMap.comp_apply,LinearMap.adjoint_inner_right]
  rfl

theorem majoranaCompression_symmetric (y:Reused.Fk (Fin d)) (hy:IsEvenFock y) (θ:ℝ) :
    (majoranaCompression y θ).IsSymmetric := by
  intro x z
  rw [← inner_conj_symm,majoranaCompression_expectation,inner_conj_symm,majoranaCompression_expectation]
  let Q:=secondBlockParity d
  let A:=majoranaRotation d θ
  let X:=blockTensor x y
  let Z:=blockTensor z y
  have hX:Q X=X:=secondBlockParity_tensor x y hy
  have hZ:Q Z=Z:=secondBlockParity_tensor z y hy
  have hQA:Q*A=star A*Q:=secondBlockParity_rotation θ
  have hQ:star Q*Q=1:=by rw [show star Q=Q from secondBlockParity_star]; exact secondBlockParity_sq
  change ⟪A X,Z⟫_ℂ=⟪X,A Z⟫_ℂ
  calc
    _ = ⟪X,star A Z⟫_ℂ:=by rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    _ = ⟪Q X,Q (A Z)⟫_ℂ:=by
      rw [hX,← mul_apply_eq_comp,hQA,mul_apply_eq_comp,hZ]
    _ = _:=by rw [← LinearMap.adjoint_inner_right,← LinearMap.star_eq_adjoint,← mul_apply_eq_comp,hQ,one_apply_eq_self]

theorem majoranaCompression_return (y:Reused.Fk (Fin d)) (θ:ℝ) :
    (⟪y,majoranaCompression y θ y⟫_ℂ).re=majoranaRotationReturn y θ := by
  rw [majoranaCompression_expectation]
  rfl

end
end YangEvenCuts
