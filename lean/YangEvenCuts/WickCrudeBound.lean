import YangEvenCuts.WickCrudeNumeric

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickCovExp_truncate (b:ℝ) {a:ℕ} (v:Form (d+d) a) :
    wickCovExp b d (gradeEmbed v)=
      ∑ j∈Finset.range (a+1),(j.factorial:ℂ)⁻¹ • (((wickOmegaScaled b d)^j) (gradeEmbed v)) := by
  obtain ⟨N,hN⟩:=wickCov_nilpotent (d:=d) b
  have hN':((-(b:ℂ)) • wickOmega d)^((a+1)+N)=0:=by rw [pow_add,hN,mul_zero]
  rw [wickCovExp,IsNilpotent.exp_eq_sum hN',LinearMap.sum_apply,Finset.sum_range_add]
  have hz:(∑ k∈Finset.range N,(((a+1+k).factorial:ℚ)⁻¹) •
      (((-(b:ℂ)) • wickOmega d)^(a+1+k)) (gradeEmbed v))=0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hh:=wickOmegaScaled_powers_zero b v (a+1+k) (by omega)
    rw [show ((-(b:ℂ)) • wickOmega d) = wickOmegaScaled b d by rfl,hh,smul_zero]
  simp only [LinearMap.smul_apply] at *
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Rat.cast_smul_eq_qsmul ℂ,Rat.cast_inv,Rat.cast_natCast]
  rfl

theorem wickFock_crude_bound (b:ℝ) {a q:ℕ} (hq:2≤q) (ha:a≤q)
    (hb:0≤b) (hd:b^2*(d:ℝ)≤q) (v:Form (d+d) a)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ) :
    ‖wickFock b (gradeEmbed v) ξ‖≤(q:ℝ)^(6*a)*‖gradeEmbed v‖*‖ξ‖ := by
  rw [wickCovariance_exp,wickCovExp_truncate,map_sum,LinearMap.sum_apply]
  calc
    _ ≤ ∑ j∈Finset.range (a+1),‖wickFock 0 ((j.factorial:ℂ)⁻¹ • (((wickOmegaScaled b d)^j) (gradeEmbed v))) ξ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j∈Finset.range (a+1),(q:ℝ)^(5*a)*‖gradeEmbed v‖*‖ξ‖ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj:2*j≤a
      · obtain ⟨w,hw⟩:=wickOmegaScaled_powers_grade b v j
        have hnorm:=wickOmega_pow_numeric b hq ha hb hd v j hj
        rw [hw] at hnorm ⊢
        rw [map_smul,LinearMap.smul_apply,norm_smul]
        have hfac:‖(j.factorial:ℂ)⁻¹‖≤1:=by
          rw [norm_inv,Complex.norm_natCast,inv_le_one₀ (by exact_mod_cast Nat.factorial_pos j)]
          exact_mod_cast Nat.factorial_pos j
        calc
          _ ≤ ‖wickFock 0 (gradeEmbed w) ξ‖:=mul_le_of_le_one_left (norm_nonneg _) hfac
          _ ≤ (q:ℝ)^(4*a)*‖gradeEmbed w‖*‖ξ‖:=wickFock_normal_uniform hq ha (by omega) w ξ hξ
          _ ≤ (q:ℝ)^(4*a)*((q:ℝ)^a*‖gradeEmbed v‖)*‖ξ‖:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by positivity)) (norm_nonneg _)
          _ = _:=by rw [←mul_assoc ((q:ℝ)^(4*a)),←pow_add,show 4*a+a=5*a by omega]
      · rw [wickOmegaScaled_powers_zero b v j (by omega),smul_zero,map_zero,LinearMap.zero_apply,norm_zero]
        positivity
    _ = (a+1:ℝ)*((q:ℝ)^(5*a)*‖gradeEmbed v‖*‖ξ‖):=by simp
    _ ≤ (q:ℝ)^a*((q:ℝ)^(5*a)*‖gradeEmbed v‖*‖ξ‖) :=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (by exact_mod_cast nat_succ_le_two_pow a : (a+1:ℝ)≤(2:ℝ)^a).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _)
    _ = _ :=by rw [←mul_assoc,←mul_assoc,←pow_add,show a+5*a=6*a by omega]

end
end YangEvenCuts
