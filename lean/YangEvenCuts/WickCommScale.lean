import YangEvenCuts.WickCommExpectation

namespace YangEvenCuts
open scoped BigOperators
section
variable {d a q:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

theorem wickComm_expect_scaled (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1)
    (ha:a≤2*wickJ q) (he:Even a) (ξ:Reused.Fk (Fin d))
    (v u:Form (d+d) a)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)-
      wickFock b (gradeEmbed u)*wickFock b (gradeEmbed v))‖≤
        (q:ℝ)^(-(2/5:ℝ))*(wickT B (wickJ q) a)^2*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  let J:=wickJ q
  have hJ:1≤J:=(wickStableNumeric hq hlarge).1
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by positivity
    linarith
  let T:=wickT B J a
  have hT:0<T:=wickT_pos hB0 hJ a
  have hTc:(T:ℂ)≠0:=by exact_mod_cast hT.ne'
  let A:=wickFock b (gradeEmbed (wickUnitCoeff v))
  let C:=wickFock b (gradeEmbed (wickUnitCoeff u))
  have h:=wickComm_expect_normalized hq hlarge b B hB hBq hb hb' ha he ξ
      (wickUnitCoeff v) (wickUnitCoeff u) (wickUnitCoeff_norm v) (wickUnitCoeff_norm u) hprev
  change ‖wickExpectation ξ (((T:ℂ)⁻¹)^2 • (A*C-C*A))‖≤_ at h
  have heq:(T:ℂ)^2 • (((T:ℂ)⁻¹)^2 • (A*C-C*A))=A*C-C*A:=by
    rw [smul_smul,←mul_pow,mul_inv_cancel₀ hTc,one_pow,one_smul]
  have hAC:‖wickExpectation ξ (A*C-C*A)‖≤(q:ℝ)^(-(2/5:ℝ))*T^2:=by
    rw [←heq,map_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
    rw [mul_comm]
    gcongr
  have hv:wickFock b (gradeEmbed v)=((‖gradeEmbed v‖:ℝ):ℂ) • A:=by
    unfold A
    rw [←map_smul,wickUnitCoeff_scale]
  have hu:wickFock b (gradeEmbed u)=((‖gradeEmbed u‖:ℝ):ℂ) • C:=by
    unfold C
    rw [←map_smul,wickUnitCoeff_scale]
  rw [hv,hu]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm ((‖gradeEmbed u‖:ℝ):ℂ),←smul_sub,map_smul,norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ (‖gradeEmbed v‖*‖gradeEmbed u‖)*((q:ℝ)^(-(2/5:ℝ))*T^2):=mul_le_mul_of_nonneg_left hAC (by positivity)
    _ = _:=by unfold T J; ring

end
end YangEvenCuts
