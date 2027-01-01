import YangEvenCuts.PhysicalRotationReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace YangEvenCuts
open scoped InnerProductSpace BigOperators

theorem rotation_angle_parameters (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/2) :
    let u:=Real.cos θ/Real.sin θ
    u/dilationG u=Real.cos θ ∧ (dilationG u)⁻¹=Real.sin θ := by
  let u:=Real.cos θ/Real.sin θ
  have hs:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hg:0<dilationG u:=dilationG_pos _
  have he:dilationG u*Real.sin θ=1:=by
    have hsq:dilationG u^2*Real.sin θ^2=1:=by
      rw [dilationG_sq]
      unfold u
      field_simp [hs.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hh: (dilationG u*Real.sin θ)^2=1^2:=by rw [mul_pow,hsq,one_pow]
    exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by norm_num) hh.le)
      (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_pos hg hs).le hh.ge)
  have hgi:(dilationG u)⁻¹=Real.sin θ:=by
    field_simp [hg.ne']
    linarith only [he]
  refine ⟨?_,hgi⟩
  rw [div_eq_mul_inv,hgi]
  field_simp [hs.ne']

theorem physicalRotationReturn_angle {d p:ℕ} (f:Form d p) (θ:ℝ) (hθ:0<θ) (hθπ:θ≤Real.pi/2) :
    (⟪blockTensor (gradeEmbed f) (gradeEmbed f),
      physicalRotationWeighted (fun _=>Real.cos θ/Real.sin θ) Finset.univ
      (blockTensor (gradeEmbed f) (gradeEmbed f))⟫_ℂ).re =
      ∑ a ∈ Finset.range (p+1),
        (Real.cos θ)^(2*(p-a))*(Real.sin θ)^(2*a)*contractionSectorPurity f a := by
  rw [physicalRotationReturn_constant_polynomial,(rotation_angle_parameters θ hθ hθπ).1,
    (rotation_angle_parameters θ hθ hθπ).2]

end YangEvenCuts
