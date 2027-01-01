import YangEvenCuts.StartingStateProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {d k:ℕ}

theorem physicalStartingState_real_scale (w A:ℝ) (f:Form d k) :
    physicalStartingState w ((A:ℂ) • f)=(A:ℂ)^2 • physicalStartingState w f := by
  unfold physicalStartingState
  have hconj:conjFock (gradeEmbed ((A:ℂ) • f))=(A:ℂ) • conjFock (gradeEmbed f):=by
    rw [gradeEmbed_smul]
    ext S
    change star ((A:ℂ)*gradeEmbed f S)=(A:ℂ)*star (gradeEmbed f S)
    rw [star_mul,show star (A:ℂ)=(A:ℂ) from Complex.conj_ofReal _]
    ring
  rw [hconj,gradeEmbed_smul,blockTensor_smul_both,← pow_two,map_smul,smul_comm]

theorem physicalStartingState_real_scale_norm (w A:ℝ) (f:Form d k) :
    ‖physicalStartingState w ((A:ℂ) • f)‖^2=A^4*‖physicalStartingState w f‖^2 := by
  rw [physicalStartingState_real_scale,norm_smul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,← pow_mul]
  rw [show (2:ℕ)*2=2*2 by rfl,show (4:ℕ)=2*2 by decide, pow_mul, pow_mul, sq_abs]

end
end YangEvenCuts
