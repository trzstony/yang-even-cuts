import YangEvenCuts.BandProjection

/-! Orthogonality of band projections and adjoints of actual rectangular
spectral blocks. This transfers the upper-direction decay to the reverse
direction with no change of constants. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem bandProj_inner (A : EndOp E) (j:ℝ) (x y:E) :
    Inner.inner ℂ (bandProj A j x) y = Inner.inner ℂ x (bandProj A j y) := by
  classical
  rw [← (gramBasis A).repr.inner_map_map (bandProj A j x) y,
    ← (gramBasis A).repr.inner_map_map x (bandProj A j y),
    PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [bandProj_repr,bandProj_repr]
  split_ifs <;> simp [RCLike.inner_apply]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem bandBlock_adjoint (A : EndOp E) (k j:ℝ) (X:EndOp E) :
    (bandBlock A k j X).adjoint=bandBlock A j k (star X) := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  simp only [Submodule.coe_inner,bandBlock_apply]
  rw [bandProj_inner,← bandProj_inner A k (x:E) (X y),bandProj_fix A j y y.property,bandProj_fix A k x x.property]
  rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]

theorem adjoint_bound_transfer (X:E→ₗ[ℂ]F) (C:ℝ) (hC:0≤C)
    (h : ∀ y:F, ‖X.adjoint y‖≤C*‖y‖) (x:E) : ‖X x‖≤C*‖x‖ := by
  by_cases hz:‖X x‖=0
  · rw [hz]; positivity
  · have hpos : 0<‖X x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hinner : ‖X x‖^2 = (Inner.inner ℂ x (X.adjoint (X x))).re := by
      rw [LinearMap.adjoint_inner_right]
      exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
    have hh := (Complex.re_le_norm (Inner.inner ℂ x (X.adjoint (X x)))).trans
      (norm_inner_le_norm (𝕜:=ℂ) x (X.adjoint (X x)))
    rw [← hinner] at hh
    have h' := hh.trans (mul_le_mul_of_nonneg_left (h (X x)) (norm_nonneg x))
    apply le_of_mul_le_mul_right _ hpos
    nlinarith [h']

#print axioms bandBlock_adjoint
end
end YangEvenCuts
