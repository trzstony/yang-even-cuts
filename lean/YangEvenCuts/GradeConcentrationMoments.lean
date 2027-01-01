import YangEvenCuts.GradeGramExpNorm
import YangEvenCuts.RankOneMoments

/-! Identify the actual normalized exterior-grade spectral measures and
their exponentials and first moments. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realHilbertGCM (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal

section
variable {n k:ℕ}
local notation "I" => Fin (Module.finrank ℂ (PlaneFock n))

noncomputable def gradeGramWeights (w:Form (2*n) 2) (x:HilbertForm (2*n) k) : I→ℝ :=
  spectralWeights (twoFormLower w) (gradeEmbed (WithLp.ofLp x))

noncomputable def gramNormalizedRates (w:Form (2*n) 2) (R:ℝ) : I→ℝ :=
  fun i => spectralRate (twoFormLower w) i/Real.sqrt R

theorem gradeGramWeights_nonneg (w:Form (2*n) 2) (x:HilbertForm (2*n) k) (i:I) :
    0≤gradeGramWeights w x i := sq_nonneg _

theorem gradeGramWeights_sum (w:Form (2*n) 2) (x:HilbertForm (2*n) k) (hx:‖x‖=1) :
    ∑ i,gradeGramWeights w x i=1 := by
  apply spectralWeights_sum
  apply le_antisymm
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [gradeEmbed_norm,← hilbertForm_normSq,hx]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [gradeEmbed_norm,← hilbertForm_normSq,hx]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gradeGram_expMoment (w:Form (2*n) 2) (R u:ℝ) (x:HilbertForm (2*n) k) :
    ‖gradeGramExp w R (u/2) x‖^2=expMoment (gradeGramWeights w x) (gramNormalizedRates w R) u := by
  rw [hilbertForm_normSq,← gradeEmbed_norm,gradeGramExp_embed,expGram_norm_sq]
  unfold expMoment gradeGramWeights gramNormalizedRates spectralWeights expGramQuad
  apply Finset.sum_congr rfl
  intro i _
  have he : 2*(u/2/Real.sqrt R)*spectralRate (twoFormLower w) i=
      u*(spectralRate (twoFormLower w) i/Real.sqrt R) := by ring
  rw [he]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gradeGram_mean (w:Form (2*n) 2) (R:ℝ) (x:HilbertForm (2*n) k) :
    ⟪x,gradeGramD w R x⟫_ℝ=∑ i,gradeGramWeights w x i*gramNormalizedRates w R i := by
  change (Inner.inner ℂ x (gradeGramD w R x)).re=_
  rw [← gradeEmbed_hilbert_inner]
  unfold gradeGramD
  rw [gradeSpectral_embed,spectralDiag_quadratic]
  apply Finset.sum_congr rfl
  intro i _
  unfold gradeGramWeights spectralWeights gramNormalizedRates spectralRate
  ring

end
end YangEvenCuts
