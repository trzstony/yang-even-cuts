import YangEvenCuts.GramFourthError
import YangEvenCuts.GradeConcentrationMoments

/-! Quantitative operator error from exact spectral moment bounds.
The center is common to all slots and need not be the slot's own mean. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem slot_concentration_error (A:EndOp E) (R m u:ℝ) (hR:0<R) (hm:0≤m) (hu:0<u)
    (hRu: u≤8*Real.sqrt R) (x:E) (hx:‖x‖=1)
    (h₂:(∑ i,spectralWeights A x i*(spectralRate A i/Real.sqrt R-m)^2)≤48/u^2)
    (h₄:(∑ i,spectralWeights A x i*(spectralRate A i/Real.sqrt R-m)^4)≤576/u^4) :
    |‖A x‖/Real.sqrt R-m|≤16/u ∧
    ‖((R⁻¹:ℝ):ℂ) • alN A x - (((‖A x‖/Real.sqrt R)^2:ℝ):ℂ) • x‖≤
      32/u*(‖A x‖/Real.sqrt R)+640/u^2 := by
  let δ := 8/u
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hRs := Real.sqrt_pos.2 hR
  have hRδ : 1/Real.sqrt R≤δ := by
    unfold δ
    apply (div_le_div_iff₀ hRs hu).mpr
    linarith
  have hsecond : ‖(normalizedGramD A R - (m:ℂ) • 1) x‖≤δ := by
    apply le_of_sq_le_sq _ hδ.le
    rw [centeredGram_moment_norm]
    apply h₂.trans
    unfold δ
    rw [div_pow]
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hfourth : ‖(((normalizedGramD A R - (m:ℂ) • 1)^2 : EndOp E)) x‖≤δ^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [centeredGram_fourth_norm]
    apply h₄.trans
    unfold δ
    rw [← pow_mul,div_pow]
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hc := gram_center_comparison A R m δ hR hm hδ.le hRδ x hx hsecond
  have he := gram_centered_residual A R m δ hR hm hδ.le hRδ x hx hsecond hfourth
  constructor
  · convert hc using 1 <;> unfold δ <;> ring
  · convert he using 1 <;> unfold δ <;> ring

end
end YangEvenCuts
