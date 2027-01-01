import YangEvenCuts.WickPreceding
import YangEvenCuts.WickDoubleFormula

namespace YangEvenCuts
section
variable {d J a:ℕ}
attribute [local irreducible] wickFock gradeEmbed

noncomputable def wickUnitCoeff (v:Form (d+d) a) : Form (d+d) a :=
  ((‖gradeEmbed v‖:ℝ):ℂ)⁻¹ • v

theorem wickUnitCoeff_norm (v:Form (d+d) a) : ‖gradeEmbed (wickUnitCoeff v)‖≤1 := by
  rw [wickUnitCoeff,gradeEmbed_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  by_cases h:‖gradeEmbed v‖=0
  · rw [h,inv_zero,zero_mul]; norm_num
  · rw [inv_mul_cancel₀ h]

theorem wickUnitCoeff_scale (v:Form (d+d) a) :
    ((‖gradeEmbed v‖:ℝ):ℂ) • gradeEmbed (wickUnitCoeff v)=gradeEmbed v := by
  by_cases h:‖gradeEmbed v‖=0
  · have hz:gradeEmbed v=0:=norm_eq_zero.mp h
    rw [h,Complex.ofReal_zero,zero_smul,hz]
  · have h':((‖gradeEmbed v‖:ℝ):ℂ)≠0:=by exact_mod_cast h
    rw [wickUnitCoeff,gradeEmbed_smul,smul_smul,mul_inv_cancel₀ h',one_smul]

noncomputable def wickResidualLetter (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (v:Form (d+d) a) : WickBoundedLetter d J :=
  wickPrecedingLetter B hB hJ ha (wickUnitCoeff v) (wickUnitCoeff_norm v)

theorem wickResidualLetter_degree (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (v:Form (d+d) a) : (wickResidualLetter B hB hJ ha v).degree=a:=rfl

theorem wickResidualLetter_apply (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (v:Form (d+d) a) :
    wickFock b (gradeEmbed v)=
      ((wickT B J a*‖gradeEmbed v‖:ℝ):ℂ) • wickFock b (gradeEmbed (wickResidualLetter B hB hJ ha v).coeff) := by
  have hT0:0<wickT B J a:=by linarith [wickT_ge_one hB hJ ha]
  have hT:((wickT B J a:ℝ):ℂ)≠0:=by exact_mod_cast hT0.ne'
  rw [wickResidualLetter,wickPrecedingLetter_apply,Complex.ofReal_mul,smul_smul]
  have he:((wickT B J a:ℝ):ℂ)*((‖gradeEmbed v‖:ℝ):ℂ)*((wickT B J a:ℝ):ℂ)⁻¹=((‖gradeEmbed v‖:ℝ):ℂ):=by field_simp
  rw [he,←map_smul,wickUnitCoeff_scale]

theorem wickResidualLetter_contract (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (v:Form (d+d) a) (ξ:Reused.Fk (Fin d))
    (h:∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J a*‖gradeEmbed w‖) :
    ‖wickFock b (gradeEmbed (wickResidualLetter B hB hJ ha v).coeff) ξ‖≤1 :=
  wickPrecedingLetter_contract b B hB hJ ha (wickUnitCoeff v) (wickUnitCoeff_norm v) ξ (h _)

end
end YangEvenCuts
