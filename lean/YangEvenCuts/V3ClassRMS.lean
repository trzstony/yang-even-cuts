import YangEvenCuts.V3StableEndpoint
import YangEvenCuts.WickBaseAggregate
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}
attribute [local irreducible] physicalOneBody centeredSymmTest expGram
theorem v3Class_pair_rms (p q J m j:ℕ) (hp:1≤p) (b α S μ:ℝ)
    (hα:0<α) (w₀:Form (2*n) 2)
    (ξ:PlaneFock n) (hξ:V3TestClass p q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (w:Form (2*n) 2) (hw:IsUnit w) (c:ℝ) (hc:0≤c)
    (hc':(w=w₀ ∧ c=Real.sqrt (S*μ))∨(inner w₀ w=0 ∧ c=0)) :
    ‖twoFormLower w ξ‖≤c+4*(p:ℝ)^(1/14:ℝ)/α ∧
      ‖star (twoFormLower w) ξ‖≤c+4*(p:ℝ)^(1/14:ℝ)/α := by
  have hx:‖ξ‖=1:=hξ.1
  have hL:1≤(p:ℝ)^(1/14:ℝ):=Real.one_le_rpow (by exact_mod_cast hp) (by norm_num)
  have hQ:wickWTest w α c ∈ wickPhysicalTests b α S μ w₀:=by
    rcases hc' with ⟨he,hc⟩|⟨he,hc⟩
    · exact Or.inr (Or.inl ⟨w,hw,he,by rw [hc]⟩)
    · exact Or.inr (Or.inr ⟨w,hw,he,by rw [hc]⟩)
  have hh:‖wickWTest w α c ξ‖≤Real.exp ((p:ℝ)^(1/14:ℝ)):=
    (hξ.2.2.2 _ hQ).trans (Real.exp_le_exp.mpr wickClassLevel_le)
  have hJ:∀ y:PlaneFock n,‖alJ (twoFormLower w) y‖≤‖y‖:=twoFormLower_commutator_bound w hw
  exact gramD_letter_rms (twoFormLower w) ξ hx α ((p:ℝ)^(1/14:ℝ)) c hα hL hc hJ hh


theorem v3Class_oneBody_rms (p q J m j:ℕ) (hp:1≤p) (b α S μ:ℝ) (hα:0<α) (w₀:Form (2*n) 2)
    (ξ:PlaneFock n) (hξ:V3TestClass p q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hH:H.IsHermitian) (hHn:wickHSsq H=1) :
    ‖physicalOneBody H ξ-((b*(Matrix.trace H).re:ℝ):ℂ) • ξ‖≤4*(p:ℝ)^(1/14:ℝ)/α := by
  let A:=physicalOneBody H
  let c:=b*(Matrix.trace H).re
  let L:ℝ:=(p:ℝ)^(1/14:ℝ)
  have hL:1≤L:=Real.one_le_rpow (by exact_mod_cast hp) (by norm_num)
  have hp:wickHTest H α c∈wickPhysicalTests b α S μ w₀:=Or.inl ⟨H,hH,hHn,rfl⟩
  have hn:wickHTest (-H) α (-c)∈wickPhysicalTests b α S μ w₀:=by
    refine Or.inl ⟨-H,hH.neg,by rw [wickHSsq_neg,hHn],?_⟩
    have he:b*(Matrix.trace (-H)).re= -c:=by simp [c,Matrix.trace_neg,Complex.neg_re,mul_neg]
    rw [he]
  have h₁:‖wickHTest H α c ξ‖≤Real.exp L:=(hξ.2.2.2 _ hp).trans (Real.exp_le_exp.mpr wickClassLevel_le)
  have h₂:‖wickHTest (-H) α (-c) ξ‖≤Real.exp L:=(hξ.2.2.2 _ hn).trans (Real.exp_le_exp.mpr wickClassLevel_le)
  have he:wickHTest H α c=centeredSymmTest A α c:=by unfold wickHTest centeredSymmTest A wickCLM; rfl
  have hf:wickHTest (-H) α (-c)=centeredSymmTest A (-α) c:=by
    have hCLM:wickCLM (physicalOneBody (-H))= -A.toContinuousLinearMap:=by
      ext x
      rw [wickCLM_apply,physicalOneBody_neg,LinearMap.neg_apply,neg_apply]
      rfl
    have harg:((α:ℂ) • wickCLM (physicalOneBody (-H)):WickCLM (2*n))=
        ((-α:ℝ):ℂ) • A.toContinuousLinearMap:=by
      rw [hCLM,smul_neg,←neg_smul,Complex.ofReal_neg]
    unfold wickHTest centeredSymmTest
    rw [harg,show -α*(-c)=α*c by ring,show -(-α)*c=α*c by ring]
  rw [he] at h₁
  rw [hf] at h₂
  exact centeredSymmTest_rms A (physicalOneBody_symmetric H hH) ξ hξ.1 α L c hα hL h₁ h₂


theorem v3Base_pair_perp (p q J m j:ℕ) (hp:1≤p) (b α S μ:ℝ)
    (hα:0<α) (w₀ w:Form (2*n) 2) (hw:IsUnit w) (hperp:inner w₀ w=0)
    (ξ:PlaneFock n) (hξ:V3TestClass p q J m j (wickPhysicalTests b α S μ w₀) ξ) :
    ‖twoFormLower w ξ‖≤4*(p:ℝ)^(1/14:ℝ)/α ∧
      ‖star (twoFormLower w) ξ‖≤4*(p:ℝ)^(1/14:ℝ)/α := by
  have h:=v3Class_pair_rms p q J m j hp b α S μ hα w₀ ξ hξ w hw 0 le_rfl (Or.inr ⟨hperp,rfl⟩)
  simpa only [zero_add] using h


theorem v3Base_pair_perp_scaled (p q J m j:ℕ) (hp:1≤p) (b α S μ:ℝ)
    (hα:0<α) (w₀ w:Form (2*n) 2) (hperp:inner w₀ w=0)
    (ξ:PlaneFock n) (hξ:V3TestClass p q J m j (wickPhysicalTests b α S μ w₀) ξ) :
    ‖twoFormLower w ξ‖≤(4*(p:ℝ)^(1/14:ℝ)/α)*Real.sqrt (normSq w) ∧
      ‖star (twoFormLower w) ξ‖≤(4*(p:ℝ)^(1/14:ℝ)/α)*Real.sqrt (normSq w) := by
  by_cases hz:normSq w=0
  · have he:w=0:=funext ((normSq_eq_zero_iff w).mp hz)
    subst w
    rw [twoFormLower_zero,star_zero,LinearMap.zero_apply,norm_zero]
    exact ⟨by positivity,by positivity⟩
  · have hpw:0<normSq w:=lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hz)
    have h:=v3Base_pair_perp p q J m j hp b α S μ hα w₀ (normForm w) (normForm_unit w hpw)
      (normForm_inner_zero w₀ w hperp) ξ hξ
    have he:(Real.sqrt (normSq w):ℂ) • normForm w=w:=pairNorm_normalization w hpw
    have hA:twoFormLower w=(Real.sqrt (normSq w):ℂ) • twoFormLower (normForm w):=by
      conv_lhs=>rw [←he]
      rw [twoFormLower_smul,Complex.star_def,Complex.conj_ofReal]
    rw [hA,star_smul,Complex.star_def,Complex.conj_ofReal,LinearMap.smul_apply,LinearMap.smul_apply,norm_smul,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ⟨(mul_le_mul_of_nonneg_left h.1 (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _),
      (mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)⟩


end
end YangEvenCuts
