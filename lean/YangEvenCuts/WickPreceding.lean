import YangEvenCuts.WickDropRatios
import YangEvenCuts.WickBaseLinear

namespace YangEvenCuts
section
variable {d J a:ℕ}

noncomputable def wickPrecedingLetter (B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (v:Form (d+d) a) (hv:‖gradeEmbed v‖≤1) : WickBoundedLetter d J where
  degree:=a
  degree_le:=ha
  coeff:=((wickT B J a:ℝ):ℂ)⁻¹ • v
  norm_le:=by
    rw [gradeEmbed_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((by norm_num : (0:ℝ)≤1).trans (wickT_ge_one hB hJ ha))]
    calc
      _ ≤ (wickT B J a)⁻¹*1:=mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (by linarith [wickT_ge_one hB hJ ha]))
      _ ≤ 1:=by rw [mul_one]; exact inv_le_one_of_one_le₀ (wickT_ge_one hB hJ ha)

theorem wickPrecedingLetter_apply (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (v:Form (d+d) a) (hv:‖gradeEmbed v‖≤1) :
    wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha v hv).coeff)=
      ((wickT B J a:ℝ):ℂ)⁻¹ • wickFock b (gradeEmbed v) := by
  unfold wickPrecedingLetter
  rw [gradeEmbed_smul,map_smul]

theorem wickPrecedingLetter_contract (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (v:Form (d+d) a) (hv:‖gradeEmbed v‖≤1) (ξ:Reused.Fk (Fin d))
    (h:‖wickFock b (gradeEmbed v) ξ‖≤wickT B J a*‖gradeEmbed v‖) :
    ‖wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ ha v hv).coeff) ξ‖≤1 := by
  have hT:=wickT_ge_one hB hJ ha
  have hT0:0<wickT B J a:=by linarith
  rw [wickPrecedingLetter_apply,LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hT0.le]
  calc
    _ ≤ (wickT B J a)⁻¹*(wickT B J a*‖gradeEmbed v‖):=by gcongr
    _ = ‖gradeEmbed v‖:=by rw [←mul_assoc,inv_mul_cancel₀ hT0.ne',one_mul]
    _ ≤ 1:=hv

theorem wickBase_linear_T (b B:ℝ) {q m:ℕ} (Tests:Set (WickOp d)) (ξ:Reused.Fk (Fin d))
    (hξ:WickTestClass q J m 1 Tests ξ) (hJ:1≤J) (v:Form (d+d) 1) :
    ‖wickFock b (gradeEmbed v) ξ‖≤wickT B J 1*‖gradeEmbed v‖ := by
  have hJ':1≤(J:ℝ):=by exact_mod_cast hJ
  have hh:=wickFock_one_norm b v ξ
  rw [hξ.1,mul_one] at hh
  rw [wickT_one]
  exact hh.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))

end
end YangEvenCuts
