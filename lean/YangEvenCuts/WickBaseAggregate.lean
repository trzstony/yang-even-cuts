import YangEvenCuts.WickQuadraticSpace
import YangEvenCuts.WickQuadraticOperators
import YangEvenCuts.WickMixedBound
import YangEvenCuts.WickClassOneBodyRMS
import YangEvenCuts.WickBasePairScaled

namespace YangEvenCuts
set_option maxHeartbeats 2000000
open scoped BigOperators
section
variable {n:ℕ}
local notation "d" => 2*n
attribute [local irreducible] physicalOneBody wickPhysicalTests wickFock gradeEmbed twoFormLower centeredPhysicalOneBody wickQuadCreCoeff wickQuadAnnCoeff wickQuadMixCoeff WickTestClass

theorem wickBase_perp_blocks_bound (q J m j:ℕ) (hq:1≤q) (b α S μ:ℝ) (hα:0<α)
    (w₀:Form d 2) (ξ:PlaneFock n) (hξ:WickTestClass q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (v:Form (d+d) 2) (hp₁:inner (wickQuadCreEmbed w₀) v=0) (hp₂:inner (wickQuadAnnEmbed w₀) v=0)
    :
    ‖wickFock b (gradeEmbed v) ξ‖≤4*(4*(q:ℝ)^(1/14:ℝ)/α)*‖gradeEmbed v‖ := by
  let D:=4*(q:ℝ)^(1/14:ℝ)/α
  have hD:0≤D:=by positivity
  rw [wickQuadCreEmbed_inner] at hp₁
  rw [wickQuadAnnEmbed_inner] at hp₂
  have hp₂':inner w₀ (wickQuadAnnCoeff v)=0:=by
    have :=congrArg star hp₂
    simpa only [star_star,star_zero] using this
  have hpureL:=wickBase_pair_perp_scaled q J m j hq b α S μ hα w₀ (wickQuadCreCoeff v) hp₁ ξ hξ
  have hpureR:=wickBase_pair_perp_scaled q J m j hq b α S μ hα w₀ (wickQuadAnnCoeff v) hp₂' ξ hξ
  have hm:=wickMixed_general_bound b D hD ξ (fun H hH hHn=>by
    have hh := @wickClass_oneBody_rms n q J m j hq b α S μ hα w₀ ξ hξ H hH hHn
    rw [Complex.ofReal_mul,hermitian_trace_real_cast H hH] at hh
    simpa only [centeredPhysicalOneBody_apply,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self] using hh) (wickQuadMixCoeff v)
  have hmass:=wickQuad_mass v
  have hL:Real.sqrt (normSq (wickQuadCreCoeff v))≤‖gradeEmbed v‖:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨norm_nonneg _,?_⟩
    rw [gradeEmbed_norm,hmass]
    linarith [normSq_nonneg (wickQuadAnnCoeff v),wickHSsq_nonneg (wickQuadMixCoeff v)]
  have hR:Real.sqrt (normSq (wickQuadAnnCoeff v))≤‖gradeEmbed v‖:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨norm_nonneg _,?_⟩
    rw [gradeEmbed_norm,hmass]
    linarith [normSq_nonneg (wickQuadCreCoeff v),wickHSsq_nonneg (wickQuadMixCoeff v)]
  have hM:Real.sqrt (wickHSsq (wickQuadMixCoeff v))≤‖gradeEmbed v‖:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨norm_nonneg _,?_⟩
    rw [gradeEmbed_norm,hmass]
    linarith [normSq_nonneg (wickQuadCreCoeff v),normSq_nonneg (wickQuadAnnCoeff v)]
  rw [wickQuadratic_decomp,←centeredPhysicalOneBody_apply,LinearMap.add_apply,LinearMap.add_apply]
  calc
    _ ≤ ‖star (twoFormLower (wickQuadCreCoeff v)) ξ‖+‖twoFormLower (wickQuadAnnCoeff v) ξ‖+
      ‖centeredPhysicalOneBody b (wickQuadMixCoeff v) ξ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ D*Real.sqrt (normSq (wickQuadCreCoeff v))+D*Real.sqrt (normSq (wickQuadAnnCoeff v))+
      2*D*Real.sqrt (wickHSsq (wickQuadMixCoeff v)):=add_le_add (add_le_add hpureL.2 hpureR.1) hm
    _ ≤ D*‖gradeEmbed v‖+D*‖gradeEmbed v‖+2*D*‖gradeEmbed v‖:=by gcongr
    _ = _ := by dsimp [D]; ring

end
end YangEvenCuts
