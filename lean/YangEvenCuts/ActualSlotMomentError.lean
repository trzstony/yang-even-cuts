import YangEvenCuts.SlotMomentError
import YangEvenCuts.PhysicalMomentAssembly

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realHilbertASME (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
section
variable {n k:ℕ}

theorem gramNormalizedRates_nonneg (w:Form (2*n) 2) (R:ℝ) (i:Fin (Module.finrank ℂ (PlaneFock n))) :
    0≤gramNormalizedRates w R i := by
  unfold gramNormalizedRates spectralRate
  exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem gradeGram_mean_nonneg (w:Form (2*n) 2) (R:ℝ) (x:HilbertForm (2*n) k) :
    0≤⟪x,gradeGramD w R x⟫_ℝ := by
  rw [gradeGram_mean]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (gradeGramWeights_nonneg w x i) (gramNormalizedRates_nonneg w R i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem grade_slot_concentration_error (w:Form (2*n) 2) (R m u:ℝ) (hR:0<R) (hm:0≤m) (hu:0<u)
    (hRu:u≤8*Real.sqrt R) (x:HilbertForm (2*n) k) (hx:‖x‖=1)
    (h₂:(∑ i,gradeGramWeights w x i*(gramNormalizedRates w R i-m)^2)≤48/u^2)
    (h₄:(∑ i,gradeGramWeights w x i*(gramNormalizedRates w R i-m)^4)≤576/u^4) :
    let A := twoFormLower w
    let v := gradeEmbed (WithLp.ofLp x)
    |‖A v‖/Real.sqrt R-m|≤16/u ∧
    ‖((R⁻¹:ℝ):ℂ) • alN A v - (((‖A v‖/Real.sqrt R)^2:ℝ):ℂ) • v‖≤
      32/u*(‖A v‖/Real.sqrt R)+640/u^2 := by
  have hv : ‖gradeEmbed (WithLp.ofLp x)‖=1 := by
    have hh : ‖gradeEmbed (WithLp.ofLp x)‖^2=1 := by rw [gradeEmbed_norm,← hilbertForm_normSq,hx,one_pow]
    nlinarith [norm_nonneg (gradeEmbed (WithLp.ofLp x))]
  exact slot_concentration_error (twoFormLower w) R m u hR hm hu hRu (gradeEmbed (WithLp.ofLp x)) hv h₂ h₄

end
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
theorem physicalCenter_nonneg (w:Form d 2) (R₁ R₂ R₃:ℝ)
    (x:HilbertForm d (2*r)) (y:HilbertForm d (2*s)) (z:HilbertForm d (2*t)) :
    0≤physicalCenter w R₁ R₂ R₃ x y z := by
  unfold physicalCenter
  exact div_nonneg (add_nonneg (add_nonneg (gradeGram_mean_nonneg _ _ _) (gradeGram_mean_nonneg _ _ _))
    (gradeGram_mean_nonneg _ _ _)) (by norm_num)
end
end YangEvenCuts
