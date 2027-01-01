import YangEvenCuts.HessianBlocks

/-! Exact slot transfer and its norm estimate once the actual even
multiplier volume identity is supplied. The abstract identity is
then instantiated on the determinant spaces. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {U V U' V':Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [FiniteDimensional ℝ U']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

theorem slot_intertwiner (B:U→ₗ[ℝ] V→ₗ[ℝ] ℝ) (B':U'→ₗ[ℝ] V'→ₗ[ℝ] ℝ)
    (C:U→ₗ[ℝ] U') (D:V'→ₗ[ℝ] V)
    (h:∀ u v, B u (D v)=B' (C u) v) :
    (bilinRiesz B.flip).comp D=(LinearMap.adjoint C).comp (bilinRiesz B'.flip) := by
  ext v
  apply ext_inner_right ℝ
  intro u
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_left,bilinRiesz_inner,LinearMap.flip_apply]
  exact h u v

theorem slot_intertwiner_adjoint (B:U→ₗ[ℝ] V→ₗ[ℝ] ℝ) (B':U'→ₗ[ℝ] V'→ₗ[ℝ] ℝ)
    (C:U→ₗ[ℝ] U') (D:V'→ₗ[ℝ] V)
    (h:∀ u v, B u (D v)=B' (C u) v) :
    (LinearMap.adjoint D).comp (bilinRiesz B)=(bilinRiesz B').comp C := by
  ext u
  apply ext_inner_right ℝ
  intro v
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_left,bilinRiesz_inner]
  exact h u v

theorem bilinRiesz_bound (B:U→ₗ[ℝ] V→ₗ[ℝ] ℝ) (K:ℝ) (hK:0≤K)
    (hB:∀ u v, |B u v|≤K*‖u‖*‖v‖) (u:U) :
    ‖bilinRiesz B u‖≤K*‖u‖ := by
  let v := bilinRiesz B u
  have h := (le_abs_self _).trans (hB u v)
  rw [← bilinRiesz_inner B,show bilinRiesz B u=v from rfl,real_inner_self_eq_norm_sq] at h
  change ‖v‖≤K*‖u‖
  by_cases hv:v=0
  · rw [hv,norm_zero]; positivity
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) (norm_pos_iff.mpr hv)

theorem slot_transfer_quad (B:U→ₗ[ℝ] V→ₗ[ℝ] ℝ) (B':U'→ₗ[ℝ] V'→ₗ[ℝ] ℝ)
    (C:U→ₗ[ℝ] U') (D:V'→ₗ[ℝ] V)
    (h:∀ u v, B u (D v)=B' (C u) v)
    (K:ℝ) (hK:0≤K) (hB':∀ u v, |B' u v|≤K*‖u‖*‖v‖) (u:U) :
    ‖(LinearMap.adjoint D) (bilinRiesz B u)‖^2≤K^2*‖C u‖^2 := by
  have he := congrArg (fun T:U→ₗ[ℝ] V' => T u) (slot_intertwiner_adjoint B B' C D h)
  simp only [LinearMap.comp_apply] at he
  rw [he]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bilinRiesz_bound B' K hK hB' (C u)) 2

end
end YangEvenCuts
