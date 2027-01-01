import YangEvenCuts.WickStableEndpoint
import YangEvenCuts.WickTestGramRMS

namespace YangEvenCuts
section
variable {n:ℕ}

theorem wickClassLevel_le {q J j:ℕ} :
    wickClassLevel q J j≤(q:ℝ)^(1/14:ℝ) := by
  unfold wickClassLevel
  apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
  have h:0≤(j:ℝ)/(2*J):=by positivity
  linarith

attribute [local irreducible] expGram

theorem wickClass_pair_rms (q J m j:ℕ) (hq:1≤q) (b α S μ:ℝ)
    (hα:0<α) (w₀:Form (2*n) 2)
    (ξ:PlaneFock n) (hξ:WickTestClass q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (w:Form (2*n) 2) (hw:IsUnit w) (c:ℝ) (hc:0≤c)
    (hc':(w=w₀ ∧ c=Real.sqrt (S*μ))∨(inner w₀ w=0 ∧ c=0)) :
    ‖twoFormLower w ξ‖≤c+4*(q:ℝ)^(1/14:ℝ)/α ∧
      ‖star (twoFormLower w) ξ‖≤c+4*(q:ℝ)^(1/14:ℝ)/α := by
  have hx:‖ξ‖=1:=hξ.1
  have hL:1≤(q:ℝ)^(1/14:ℝ):=Real.one_le_rpow (by exact_mod_cast hq) (by norm_num)
  have hQ:wickWTest w α c ∈ wickPhysicalTests b α S μ w₀:=by
    rcases hc' with ⟨he,hc⟩|⟨he,hc⟩
    · exact Or.inr (Or.inl ⟨w,hw,he,by rw [hc]⟩)
    · exact Or.inr (Or.inr ⟨w,hw,he,by rw [hc]⟩)
  have hh:‖wickWTest w α c ξ‖≤Real.exp ((q:ℝ)^(1/14:ℝ)):=
    (hξ.2.2.2 _ hQ).trans (Real.exp_le_exp.mpr wickClassLevel_le)
  have hJ:∀ y:PlaneFock n,‖alJ (twoFormLower w) y‖≤‖y‖:=twoFormLower_commutator_bound w hw
  exact gramD_letter_rms (twoFormLower w) ξ hx α ((q:ℝ)^(1/14:ℝ)) c hα hL hc hJ hh

end
end YangEvenCuts
