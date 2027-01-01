import YangEvenCuts.HessianBlocks

/-! The spectral gap in quadratic-form language on the full
orthogonal complement of the maximizing direction. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem real_orthogonal_remainder (x u:E) (hx:‖x‖=1) :
    ⟪x,u-⟪x,u⟫_ℝ • x⟫_ℝ=0 := by
  rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hx]
  ring

theorem real_orthogonal_remainder_norm (x u:E) (hx:‖x‖=1) :
    ‖u-⟪x,u⟫_ℝ • x‖^2=‖u‖^2-⟪x,u⟫_ℝ^2 := by
  rw [norm_sub_sq_real,inner_smul_right,real_inner_comm u x,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx]
  ring

end

section
variable {U V W:Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem hessian_quadratic_gap (B:RealTrilinear U V W)
    (hB:∀ u v w, |B u v w|≤‖u‖*‖v‖*‖w‖)
    (x u:U) (y v:V) (z w:W)
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1) (hm:B x y z=1)
    (hortho:⟪x,u⟫_ℝ+⟪y,v⟫_ℝ+⟪z,w⟫_ℝ=0) :
    B u v z+B u y w+B x v w≤(‖u‖^2+‖v‖^2+‖w‖^2)/2 := by
  let a := ⟪x,u⟫_ℝ
  let b := ⟪y,v⟫_ℝ
  let c := ⟪z,w⟫_ℝ
  let u₀ := u-a • x
  let v₀ := v-b • y
  let w₀ := w-c • z
  have hu₀ : ⟪x,u₀⟫_ℝ=0 := real_orthogonal_remainder x u hx
  have hv₀ : ⟪y,v₀⟫_ℝ=0 := real_orthogonal_remainder y v hy
  have hw₀ : ⟪z,w₀⟫_ℝ=0 := real_orthogonal_remainder z w hz
  have huN : ‖u₀‖^2=‖u‖^2-a^2 := real_orthogonal_remainder_norm x u hx
  have hvN : ‖v₀‖^2=‖v‖^2-b^2 := real_orthogonal_remainder_norm y v hy
  have hwN : ‖w₀‖^2=‖w‖^2-c^2 := real_orthogonal_remainder_norm z w hz
  have h0 := maximum_second_variation B hB x u₀ y v₀ z w₀ hx hy hz hm hu₀ hv₀ hw₀
  rw [huN,hvN,hwN] at h0
  obtain ⟨h1,h2,h3⟩ := trilinear_stationarity B hB x y z hx hy hz hm
  have eu : u=u₀+a • x := by dsimp [u₀]; abel
  have ev : v=v₀+b • y := by dsimp [v₀]; abel
  have ew : w=w₀+c • z := by dsimp [w₀]; abel
  have he1 : B u v z=B u₀ v₀ z+a*b := by
    conv_lhs => rw [eu,ev]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      h1 u₀,h2 v₀,hu₀,hv₀,hm]
    ring
  have he2 : B u y w=B u₀ y w₀+a*c := by
    conv_lhs => rw [eu,ew]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      h1 u₀,h3 w₀,hu₀,hw₀,hm]
    ring
  have he3 : B x v w=B x v₀ w₀+b*c := by
    conv_lhs => rw [ev,ew]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      h2 v₀,h3 w₀,hv₀,hw₀,hm]
    ring
  have hsum : a+b+c=0 := hortho
  have hline : a*b+a*c+b*c≤0 := by nlinarith [congrArg (fun r:ℝ => r^2) hsum,sq_nonneg a,sq_nonneg b,sq_nonneg c]
  linarith [h0,he1,he2,he3,sq_nonneg a,sq_nonneg b,sq_nonneg c]

end
end YangEvenCuts
