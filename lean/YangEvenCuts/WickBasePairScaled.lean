import YangEvenCuts.WickBasePair

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}

theorem normForm_inner_zero (w v:Form (2*n) 2) (h:inner w v=0) :
    inner w (normForm v)=0 := by
  unfold normForm inner
  change (∑ I,star (w I)*((((Real.sqrt (normSq v))⁻¹:ℝ):ℂ)*v I))=0
  have hh: (∑ I,star (w I)*v I)=0:=h
  rw [←mul_zero (((Real.sqrt (normSq v))⁻¹:ℝ):ℂ),←hh,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  ring

theorem wickBase_pair_perp_scaled (q J m j:ℕ) (hq:1≤q) (b α S μ:ℝ)
    (hα:0<α) (w₀ w:Form (2*n) 2) (hp:inner w₀ w=0)
    (ξ:PlaneFock n) (hξ:WickTestClass q J m j (wickPhysicalTests b α S μ w₀) ξ) :
    ‖twoFormLower w ξ‖≤(4*(q:ℝ)^(1/14:ℝ)/α)*Real.sqrt (normSq w) ∧
      ‖star (twoFormLower w) ξ‖≤(4*(q:ℝ)^(1/14:ℝ)/α)*Real.sqrt (normSq w) := by
  by_cases hz:normSq w=0
  · have he:w=0:=funext ((normSq_eq_zero_iff w).mp hz)
    subst w
    rw [twoFormLower_zero,star_zero,LinearMap.zero_apply,norm_zero]
    exact ⟨by positivity,by positivity⟩
  · have hpw:0<normSq w:=lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hz)
    have h:=wickBase_pair_perp q J m j hq b α S μ hα w₀ (normForm w) (normForm_unit w hpw)
      (normForm_inner_zero w₀ w hp) ξ hξ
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
