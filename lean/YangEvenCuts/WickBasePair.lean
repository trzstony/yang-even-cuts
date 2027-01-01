import YangEvenCuts.WickClassPairRMS
import YangEvenCuts.WickBaseNumeric

namespace YangEvenCuts
section
variable {n:ℕ}

theorem wickBase_pair_leading (q J m j:ℕ) (hq:1≤q) (b α S μ:ℝ)
    (hα:0<α) (hS₁:(q:ℝ)/4≤S) (hS₂:S≤q/2) (hμ:0≤μ) (hμ₂:μ≤2)
    (hD:4*(q:ℝ)^(1/14:ℝ)/α≤(q:ℝ)^(1/3:ℝ)/100)
    (w₀:Form (2*n) 2) (hw:IsUnit w₀)
    (ξ:PlaneFock n) (hξ:WickTestClass q J m j (wickPhysicalTests b α S μ w₀) ξ) :
    ‖twoFormLower w₀ ξ‖^2+‖star (twoFormLower w₀) ξ‖^2≤2*S*(μ+(q:ℝ)^(-(1/6:ℝ))) := by
  have h:=wickClass_pair_rms q J m j hq b α S μ hα w₀ ξ hξ w₀ hw _ (Real.sqrt_nonneg _) (Or.inl ⟨rfl,rfl⟩)
  have hq':1≤(q:ℝ):=by exact_mod_cast hq
  have hD0:0≤4*(q:ℝ)^(1/14:ℝ)/α:=by positivity
  have hh:=wickBase_pair_square q S μ _ hq' hS₁ hS₂ hμ hμ₂ hD0 hD
  have h₁:=pow_le_pow_left₀ (norm_nonneg _) h.1 2
  have h₂:=pow_le_pow_left₀ (norm_nonneg _) h.2 2
  nlinarith

theorem wickBase_pair_perp (q J m j:ℕ) (hq:1≤q) (b α S μ:ℝ)
    (hα:0<α) (w₀ w:Form (2*n) 2) (hw:IsUnit w) (hp:inner w₀ w=0)
    (ξ:PlaneFock n) (hξ:WickTestClass q J m j (wickPhysicalTests b α S μ w₀) ξ) :
    ‖twoFormLower w ξ‖≤4*(q:ℝ)^(1/14:ℝ)/α ∧
      ‖star (twoFormLower w) ξ‖≤4*(q:ℝ)^(1/14:ℝ)/α := by
  have h:=wickClass_pair_rms q J m j hq b α S μ hα w₀ ξ hξ w hw 0 le_rfl (Or.inr ⟨hp,rfl⟩)
  simpa only [zero_add] using h

end
end YangEvenCuts
