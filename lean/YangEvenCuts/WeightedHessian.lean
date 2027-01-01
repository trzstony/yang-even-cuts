import YangEvenCuts.HessianOperator

/-! Dimension-free weighted row averaging, retaining the precise
factor from each of the two off-diagonal block maps. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {U V W:Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def weightedThreeNormSq (D₁:U→ₗ[ℝ] U) (D₂:V→ₗ[ℝ] V) (D₃:W→ₗ[ℝ] W)
    (p:RealThreeSum U V W) : ℝ :=
    ‖D₁ p.fst‖^2+‖D₂ p.snd.fst‖^2+‖D₃ p.snd.snd‖^2

theorem half_pair_sq (a b:U) :
    ‖(1/2:ℝ) • (a+b)‖^2≤(‖a‖^2+‖b‖^2)/2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have h := norm_add_le a b
  have h' := pow_le_pow_left₀ (norm_nonneg (a+b)) h 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem weighted_row_average
    (D₁:U→ₗ[ℝ] U) (D₂:V→ₗ[ℝ] V) (D₃:W→ₗ[ℝ] W)
    (T₁₂:V→ₗ[ℝ] U) (T₁₃:W→ₗ[ℝ] U) (T₂₁:U→ₗ[ℝ] V)
    (T₂₃:W→ₗ[ℝ] V) (T₃₁:U→ₗ[ℝ] W) (T₃₂:V→ₗ[ℝ] W)
    (C:ℝ) (h12:∀ v, ‖D₁ (T₁₂ v)‖^2≤C*‖D₂ v‖^2)
    (h13:∀ w, ‖D₁ (T₁₃ w)‖^2≤C*‖D₃ w‖^2)
    (h21:∀ u, ‖D₂ (T₂₁ u)‖^2≤C*‖D₁ u‖^2)
    (h23:∀ w, ‖D₂ (T₂₃ w)‖^2≤C*‖D₃ w‖^2)
    (h31:∀ u, ‖D₃ (T₃₁ u)‖^2≤C*‖D₁ u‖^2)
    (h32:∀ v, ‖D₃ (T₃₂ v)‖^2≤C*‖D₂ v‖^2)
    (p:RealThreeSum U V W) :
    weightedThreeNormSq D₁ D₂ D₃
      (realThreeVec ((1/2:ℝ) • (T₁₂ p.snd.fst+T₁₃ p.snd.snd))
       ((1/2:ℝ) • (T₂₁ p.fst+T₂₃ p.snd.snd))
       ((1/2:ℝ) • (T₃₁ p.fst+T₃₂ p.snd.fst))) ≤
      C*weightedThreeNormSq D₁ D₂ D₃ p := by
  have h1 := half_pair_sq (D₁ (T₁₂ p.snd.fst)) (D₁ (T₁₃ p.snd.snd))
  have h2 := half_pair_sq (D₂ (T₂₁ p.fst)) (D₂ (T₂₃ p.snd.snd))
  have h3 := half_pair_sq (D₃ (T₃₁ p.fst)) (D₃ (T₃₂ p.snd.fst))
  change ‖D₁ ((1/2:ℝ) • (T₁₂ p.snd.fst+T₁₃ p.snd.snd))‖^2+
    ‖D₂ ((1/2:ℝ) • (T₂₁ p.fst+T₂₃ p.snd.snd))‖^2+
    ‖D₃ ((1/2:ℝ) • (T₃₁ p.fst+T₃₂ p.snd.fst))‖^2 ≤
      C*(‖D₁ p.fst‖^2+‖D₂ p.snd.fst‖^2+‖D₃ p.snd.snd‖^2)
  simp only [map_smul,map_add]
  linarith [h12 p.snd.fst,h13 p.snd.snd,h21 p.fst,h23 p.snd.snd,h31 p.fst,h32 p.snd.fst]

end
end YangEvenCuts
