import YangEvenCuts.WickPeak
import YangEvenCuts.WickContractionCost
import YangEvenCuts.WickOddFirst

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d k:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

theorem wickContract_optimize (b:ℝ) (ξ:Reused.Fk (Fin d)) (v:Form (d+d) (2+k))
    (z:Form (d+d) 2) (M:ℝ) (hM:0≤M) (hF:0<‖wickFock b (gradeEmbed v) ξ‖)
    (hpeak:∀ u:Form (d+d) (2+k),Inner.inner ℂ (wickFock b (gradeEmbed v) ξ) (wickFock b (gradeEmbed u) ξ)=
      ((‖wickFock b (gradeEmbed v) ξ‖^2:ℝ):ℂ)*Inner.inner ℂ (gradeEmbed v) (gradeEmbed u))
    (hprod:∀ u:Form (d+d) k,‖wickFock b (wedgeFock (gradeEmbed u) (gradeEmbed z)) ξ‖≤M*‖gradeEmbed u‖) :
    ‖wickFock b (gradeEmbed v) ξ‖*‖gradeEmbed (contraction (cutCoeff v) z)‖≤M := by
  let x:Form (d+d) k:=contraction (cutCoeff v) z
  let X:=‖gradeEmbed x‖
  let F:=‖wickFock b (gradeEmbed v) ξ‖
  by_cases hz:X=0
  · change F*X≤M; rw [hz,mul_zero]; exact hM
  have hX:0<X:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hp:=hpeak (wedge z x)
  have hinner:Inner.inner ℂ (gradeEmbed v) (gradeEmbed (wedge z x))=
      (X^2:ℂ):=by
    rw [←inner_conj_symm (𝕜:=ℂ) (gradeEmbed v) (gradeEmbed (wedge z x)),gradeEmbed_inner,inner_wedge_eq_cut]
    change star (inner x x)=_
    rw [←gradeEmbed_inner,inner_self_eq_norm_sq_to_K]
    simp [X,Complex.ofReal_pow]
  rw [hinner] at hp
  have hW:wedgeFock (gradeEmbed x) (gradeEmbed z)=gradeEmbed (wedge z x):=by
    rw [wedgeFock_grade_comm 2 k z x]
    -- explicit commutation exponent is even
    rw [show 2*k=2*k by rfl,pow_mul]
    norm_num
    rw [wedgeFock_grade]
  have hs:=hprod x
  rw [hW] at hs
  have hm:=norm_inner_le_norm (𝕜:=ℂ) (wickFock b (gradeEmbed v) ξ) (wickFock b (gradeEmbed (wedge z x)) ξ)
  rw [hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hm
  change F^2*X^2≤F*‖wickFock b (gradeEmbed (wedge z x)) ξ‖ at hm
  have H:=hm.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  change F*X≤M
  apply le_of_mul_le_mul_right _ (mul_pos hF hX)
  nlinarith only [H]

end
end YangEvenCuts
