import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A dimension-free mixed bound by complex polarization. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem polarization_norm_sq (v w:V) :
    ‖v+w‖^2+‖v-w‖^2+‖v+Complex.I • w‖^2+‖v-Complex.I • w‖^2 =
      4*(‖v‖^2+‖w‖^2) := by
  rw [norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)]
  simp only [norm_smul,Complex.norm_I,one_mul]
  ring

theorem polarization_bound_unit (B:V→V→W) (C:ℝ) (hC:0≤C)
    (hDiag:∀ x:V, ‖B x x‖≤C*‖x‖^2)
    (hPol:∀ v w:V, (4:ℂ) • B v w =
      B (v+w) (v+w)-B (v-w) (v-w) -
        Complex.I • (B (v+Complex.I • w) (v+Complex.I • w)-B (v-Complex.I • w) (v-Complex.I • w)))
    (v w:V) (hv:‖v‖=1) (hw:‖w‖=1) :
    ‖B v w‖≤2*C := by
  have h1 := norm_sub_le (B (v+w) (v+w)-B (v-w) (v-w))
    (Complex.I • (B (v+Complex.I • w) (v+Complex.I • w)-B (v-Complex.I • w) (v-Complex.I • w)))
  have h2 := norm_sub_le (B (v+w) (v+w)) (B (v-w) (v-w))
  have h3 := norm_sub_le (B (v+Complex.I • w) (v+Complex.I • w)) (B (v-Complex.I • w) (v-Complex.I • w))
  rw [← hPol v w,norm_smul,show ‖(4:ℂ)‖=4 by norm_num,norm_smul,Complex.norm_I,one_mul] at h1
  have h := polarization_norm_sq v w
  rw [hv,hw] at h
  have hsum := congrArg (fun x:ℝ => C*x) h
  linarith [hDiag (v+w),hDiag (v-w),hDiag (v+Complex.I • w),hDiag (v-Complex.I • w)]

end
end YangEvenCuts

namespace YangEvenCuts
section
variable {V W:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem polarization_bound (B:V→V→W) (C:ℝ) (hC:0≤C)
    (hDiag:∀ x:V, ‖B x x‖≤C*‖x‖^2)
    (hPol:∀ v w:V, (4:ℂ) • B v w =
      B (v+w) (v+w)-B (v-w) (v-w) -
        Complex.I • (B (v+Complex.I • w) (v+Complex.I • w)-B (v-Complex.I • w) (v-Complex.I • w)))
    (hScale:∀ (a b:ℝ) (v w:V), B ((a:ℂ) • v) ((b:ℂ) • w) = ((a*b:ℝ):ℂ) • B v w)
    (v w:V) : ‖B v w‖≤2*C*‖v‖*‖w‖ := by
  by_cases hv:v=0
  · subst v
    have hh := hScale 0 1 (0:V) w
    simp at hh
    simp [hh]
  by_cases hw:w=0
  · subst w
    have hh := hScale 1 0 v (0:V)
    simp at hh
    simp [hh]
  let v' := ((‖v‖⁻¹:ℝ):ℂ) • v
  let w' := ((‖w‖⁻¹:ℝ):ℂ) • w
  have hvp := norm_pos_iff.mpr hv
  have hwp := norm_pos_iff.mpr hw
  have hv' : ‖v'‖=1 := by
    dsimp [v']; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hvp.le)]
    exact inv_mul_cancel₀ hvp.ne'
  have hw' : ‖w'‖=1 := by
    dsimp [w']; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hwp.le)]
    exact inv_mul_cancel₀ hwp.ne'
  have h := polarization_bound_unit B C hC hDiag hPol v' w' hv' hw'
  have hve : ((‖v‖:ℝ):ℂ) • v'=v := by
    dsimp [v']; rw [smul_smul,mul_inv_cancel₀ hvp.ne',one_smul]
  have hwe : ((‖w‖:ℝ):ℂ) • w'=w := by
    dsimp [w']; rw [smul_smul,mul_inv_cancel₀ hwp.ne',one_smul]
  have he : B v w = ((‖v‖*‖w‖:ℝ):ℂ) • B v' w' := by
    rw [← hScale, hve,hwe]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hvp.le hwp.le)]

end
end YangEvenCuts
