import YangEvenCuts.GradePowerAdjoint
import YangEvenCuts.CoshResidualAssembly

/-! Sum the shifted-degree transfer at the paper's normalized scales.
The ratio (R_i/R_j)^h is incorporated in K_*, not discarded. -/
namespace YangEvenCuts
open scoped BigOperators

theorem lower_power_high_support {n q:ℕ} (w:Form (2*n) 2) (f:PlaneFock n)
    (hf:∀ S:Finset (Fin (2*n)), q<S.card → f S=0)
    (h:ℕ) (S:Finset (Fin (2*n))) (hS:q<S.card+2*h) :
    ((twoFormLower w)^h) f S=0 := by
  induction h generalizing S with
  | zero => rw [pow_zero,one_apply_eq_self]; exact hf S (by omega)
  | succ h ih =>
    rw [pow_succ',mul_apply_eq_comp]
    by_cases hh:2*h≤q
    · apply twoFormLower_high_zero (q:=q-2*h)
      · intro T hT; exact ih T (by omega)
      · omega
    · have hz : ((twoFormLower w)^h) f=0 := by
        ext T
        exact ih T (by omega)
      rw [hz,LinearMap.map_zero,PiLp.zero_apply]

theorem lower_power_grade_zero {n k:ℕ} (w:Form (2*n) 2) (x:Form (2*n) k) (h:ℕ) (hk:k<2*h) :
    ((twoFormLower w)^h) (gradeEmbed x)=0 := by
  ext S
  rw [PiLp.zero_apply]
  apply lower_power_high_support (q:=k) w (gradeEmbed x)
  · intro T hT; rw [gradeEmbed_at,dif_neg (by omega)]
  · omega

section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem orderedH_scaled_transfer (A:EndOp E) (B:EndOp F) (x:E) (y:F) (m:ℕ)
    (R₁ R₂ C u:ℝ) (hR₁:0<R₁) (hR₂:0<R₂)
    (h:∀ h≤m, (R₁/R₂)^h*‖(B^h) y‖^2≤C*‖(A^h) x‖^2) :
    orderedH B m y (u/Real.sqrt R₂)≤C*orderedH A m x (u/Real.sqrt R₁) := by
  unfold orderedH
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro j hj
  have hj' : j≤m := by simpa using (Finset.mem_range.mp hj : j<m+1)
  have h1 : 0<(Real.sqrt R₁) := Real.sqrt_pos.mpr hR₁
  have h2 : 0<(Real.sqrt R₂) := Real.sqrt_pos.mpr hR₂
  have hw (R:ℝ) (hR:0<R) : (u/Real.sqrt R)^(2*j) = u^(2*j)/(R^j) := by
    rw [div_pow,show 2*j=2*j by rfl,pow_mul (Real.sqrt R),Real.sq_sqrt hR.le]
  rw [hw R₂ hR₂,hw R₁ hR₁]
  have he : u^(2*j)/(R₂^j)/((2*j).factorial:ℝ)*‖(B^j) y‖^2 =
     (u^(2*j)/(R₁^j)/((2*j).factorial:ℝ))*((R₁/R₂)^j*‖(B^j) y‖^2) := by
    rw [div_pow]
    have ha : R₁^j≠0 := pow_ne_zero _ hR₁.ne'
    have hb : R₂^j≠0 := pow_ne_zero _ hR₂.ne'
    field_simp
  rw [he]
  have hp : 0≤u^(2*j)/(R₁^j)/((2*j).factorial:ℝ) := by rw [pow_mul]; positivity
  calc
    _ ≤ (u^(2*j)/(R₁^j)/((2*j).factorial:ℝ))*(C*‖(A^j) x‖^2) := mul_le_mul_of_nonneg_left (h j hj') hp
    _ = _ := by ring

theorem exp_scaled_transfer_of_powers (A P:EndOp E) (B Q:EndOp F) (x:E) (y:F) (m:ℕ)
    (R₁ R₂ C u:ℝ) (hR₁:0<R₁) (hR₂:0<R₂) (hC:0≤C)
    (h:∀ h≤m, (R₁/R₂)^h*‖(B^h) y‖^2≤C*‖(A^h) x‖^2)
    (hlo:expGramQuad Q y (u/Real.sqrt R₂)/4≤orderedH B m y (u/Real.sqrt R₂))
    (hhi:orderedH A m x (u/Real.sqrt R₁)≤2*expGramQuad P x (u/Real.sqrt R₁)) :
    expGramQuad Q y (u/Real.sqrt R₂)≤8*C*expGramQuad P x (u/Real.sqrt R₁) := by
  have h' := orderedH_scaled_transfer A B x y m R₁ R₂ C u hR₁ hR₂ h
  have hh := hlo.trans (h'.trans (mul_le_mul_of_nonneg_left hhi hC))
  linarith

end
end YangEvenCuts
