import YangEvenCuts.PrimitiveExpansionCoefficients

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d q:ℕ}

theorem primitiveExpansionTerm_orthogonal_top (f:Form d q) (j i:ℕ) (hi:i<j)
    (v:CopyFock (Fin d)) (hv:MatrixLevel j v) (hp:primitiveC d v=0) :
    ⟪primitiveExpansionTerm f j i,v⟫_ℂ=0 := by
  unfold primitiveExpansionTerm primitiveDividedRaise
  rw [inner_smul_left,inner_smul_left]
  have h:=primitive_raised_inner_zero (primitiveProjection d i (primitiveGramPower f i)) v j hv hp (j-i) 0 (by omega)
  rw [pow_zero,one_apply_eq_self] at h
  rw [h,mul_zero,mul_zero]

theorem primitiveGram_expansion (f:Form d q) (hd:2*q≤d) (j:ℕ) (hj:j≤q) :
    primitiveGramPower f j=∑ i∈Finset.range (j+1),primitiveExpansionTerm f j i := by
  induction j with
  | zero =>
    rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,primitiveExpansionTerm_self]
    exact (primitive_level_zero _ (primitiveGramPower_level f 0 (by omega))).symm
  | succ j ih =>
    let R:=∑ i∈Finset.range (j+1),primitiveExpansionTerm f (j+1) i
    let v:=primitiveGramPower f (j+1)-R
    have hR:MatrixLevel (j+1) R:=by
      apply (matrixLevelSubmodule d (j+1)).sum_mem
      intro i hi
      exact primitiveExpansionTerm_level f _ _ (by have :=Finset.mem_range.mp hi; omega)
    have hv:MatrixLevel (j+1) v:=(matrixLevelSubmodule d (j+1)).sub_mem (primitiveGramPower_level f _ hj) hR
    have hp:primitiveC d v=0:=by
      unfold v R
      rw [map_sub,primitiveGramPower_lower f j (by omega),map_sum]
      have hsum: (∑ i∈Finset.range (j+1),primitiveC d (primitiveExpansionTerm f (j+1) i))=
          ((q-j:ℕ):ℂ) • (∑ i∈Finset.range (j+1),primitiveExpansionTerm f j i):=by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact primitiveExpansionTerm_lower f j i hd (by have :=Finset.mem_range.mp hi; omega) (by omega)
      rw [hsum,← ih (by omega),sub_self]
    have hproj:primitiveProjection d (j+1) (primitiveGramPower f (j+1))=v:=by
      apply primitiveProjection_eq_of_orthogonal _ v _ hv hp
      intro w hw hwP
      have he:primitiveGramPower f (j+1)-v=R:=by dsimp [v]; abel
      rw [he]
      unfold R
      rw [sum_inner]
      apply Finset.sum_eq_zero
      intro i hi
      exact primitiveExpansionTerm_orthogonal_top f _ _ (Finset.mem_range.mp hi) w hw hwP
    rw [Finset.sum_range_succ,primitiveExpansionTerm_self,hproj]
    change primitiveGramPower f (j+1)=R+v
    unfold v
    abel

theorem primitiveExpansionTerm_orthogonal (f:Form d q) (l i j:ℕ) (hij:i<j) (hjl:j≤l) :
    ⟪primitiveExpansionTerm f l i,primitiveExpansionTerm f l j⟫_ℂ=0 := by
  unfold primitiveExpansionTerm
  rw [inner_smul_left,inner_smul_right]
  have h:=primitive_divided_orthogonality (primitiveProjection d i (primitiveGramPower f i))
    (primitiveProjection d j (primitiveGramPower f j)) i j l hij hjl
    (primitiveProjection_mem _ _).1 (primitiveProjection_mem _ _).2
  change ⟪primitiveDividedRaise _ _,primitiveDividedRaise _ _⟫_ℂ=0 at h
  rw [h,mul_zero,mul_zero]

theorem primitiveExpansionTerm_norm (f:Form d q) (j i:ℕ) (hd:2*q≤d) (hi:i≤j) (hj:j≤q) :
    ‖primitiveExpansionTerm f j i‖^2=
      (primitiveRatio d q i j)^2*((d-2*i).choose (j-i):ℝ)*‖primitiveProjection d i (primitiveGramPower f i)‖^2 := by
  unfold primitiveExpansionTerm primitiveDividedRaise
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    primitive_divided_power_norm _ _ (primitiveProjection_mem _ _).1 (primitiveProjection_mem _ _).2 (by omega)
    (j-i) (by omega)]
  ring

theorem primitiveGram_purity_expansion (f:Form d q) (hd:2*q≤d) (j:ℕ) (hj:j≤q) :
    contractionSectorPurity f j=
      ∑ i∈Finset.range (j+1),(primitiveRatio d q i j)^2*((d-2*i).choose (j-i):ℝ)*‖primitiveProjection d i (primitiveGramPower f i)‖^2 := by
  rw [← primitiveGramPower_normSq f j hj,primitiveGram_expansion f hd j hj]
  have ho:∀ i∈Finset.range (j+1),∀ k∈Finset.range (j+1),i≠k→⟪primitiveExpansionTerm f j i,primitiveExpansionTerm f j k⟫_ℂ=0:=by
    intro i hi k hk hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact primitiveExpansionTerm_orthogonal f j i k h (by have :=Finset.mem_range.mp hk; omega)
    · rw [inner_eq_zero_symm]
      exact primitiveExpansionTerm_orthogonal f j k i h (by have :=Finset.mem_range.mp hi; omega)
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ) (∑ i∈Finset.range (j+1),primitiveExpansionTerm f j i)]
  rw [sum_inner]
  change (∑ i∈Finset.range (j+1),⟪primitiveExpansionTerm f j i,∑ k∈Finset.range (j+1),primitiveExpansionTerm f j k⟫_ℂ).re=_
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [show (⟪primitiveExpansionTerm f j i,primitiveExpansionTerm f j i⟫_ℂ).re=‖primitiveExpansionTerm f j i‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,primitiveExpansionTerm_norm f j i hd (by have :=Finset.mem_range.mp hi; omega) hj]
  · intro k hk hne; exact ho i hi k hk hne.symm
  · intro h; exact (h hi).elim

end
end YangEvenCuts
