import YangEvenCuts.VolumeTransfer
import YangEvenCuts.SlotIntertwiner
import YangEvenCuts.VolumeHessian

/-! Real-linear degree-shifted creation and exact slot transfer for
the actual exterior volume, in the original Hilbert coordinate norms. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realGradeHilbert (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteGradeHilbert (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

noncomputable def gradePowerCreate {n k:ℕ} (w:Form (2*n) 2) (h:ℕ) :
    HilbertForm (2*n) k →ₗ[ℝ] HilbertForm (2*n) (2*h+k) where
  toFun x := WithLp.toLp 2 fun S => ((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x)) S.val
  map_add' x y := by
    ext S
    change ((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp (x+y))) S.val=_
    rw [WithLp.ofLp_add,gradeEmbed_add,map_add]
    rfl
  map_smul' a x := by
    ext S
    change ((star (twoFormLower w))^h) (gradeEmbed ((a:ℂ) • WithLp.ofLp x)) S.val=
      (a:ℂ)*((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x)) S.val
    rw [gradeEmbed_smul,map_smul]
    rfl

theorem gradePowerCreate_embed {n k:ℕ} (w:Form (2*n) 2) (h:ℕ) (x:HilbertForm (2*n) k) :
    gradeEmbed (WithLp.ofLp (gradePowerCreate w h x))=
      ((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x)) := by
  obtain ⟨v,hv⟩ := twoForm_power_grade w (WithLp.ofLp x) h
  rw [hv]
  apply congrArg gradeEmbed
  funext S
  change ((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x)) S.val=v S
  rw [hv,gradeEmbed_at,dif_pos S.property]

/-- The bilinear fixed-slot volume, with an arbitrary positive
normalization (the same M is used in both degree triples). -/
noncomputable def shiftedVolumeBilin {d k l m:ℕ} (h:k+l+m=d)
    (M:ℝ) (z:HilbertForm d m) : HilbertForm d k →ₗ[ℝ] HilbertForm d l →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => (topCoefficient (regrade h (wedge (wedge (WithLp.ofLp x) (WithLp.ofLp y)) (WithLp.ofLp z)))).re/M
      map_add' := by
        intro y v
        rw [WithLp.ofLp_add,wedge_add_right,wedge_add_left,regrade_add,topCoefficient_add,Complex.add_re,add_div]
      map_smul' := by
        intro a y
        change (topCoefficient (regrade h (wedge (wedge (WithLp.ofLp x) ((a:ℂ) • WithLp.ofLp y)) (WithLp.ofLp z)))).re/M =
          a*((topCoefficient (regrade h (wedge (wedge (WithLp.ofLp x) (WithLp.ofLp y)) (WithLp.ofLp z)))).re/M)
        rw [wedge_smul_right,wedge_smul_left,regrade_smul,topCoefficient_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
        ring }
  map_add' := by
    intro x u
    ext y
    change (topCoefficient (regrade h (wedge (wedge (WithLp.ofLp (x+u)) (WithLp.ofLp y)) (WithLp.ofLp z)))).re/M =
      (topCoefficient (regrade h (wedge (wedge (WithLp.ofLp x) (WithLp.ofLp y)) (WithLp.ofLp z)))).re/M+
      (topCoefficient (regrade h (wedge (wedge (WithLp.ofLp u) (WithLp.ofLp y)) (WithLp.ofLp z)))).re/M
    rw [WithLp.ofLp_add,wedge_add_left,wedge_add_left,regrade_add,topCoefficient_add,Complex.add_re,add_div]
  map_smul' := by
    intro a x
    ext y
    change (topCoefficient (regrade h (wedge (wedge ((a:ℂ) • WithLp.ofLp x) (WithLp.ofLp y)) (WithLp.ofLp z)))).re/M =
      a*((topCoefficient (regrade h (wedge (wedge (WithLp.ofLp x) (WithLp.ofLp y)) (WithLp.ofLp z)))).re/M)
    rw [wedge_smul_left,wedge_smul_left,regrade_smul,topCoefficient_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring

theorem shiftedVolumeBilin_apply {d k l m:ℕ} (h:k+l+m=d) (M:ℝ)
    (x:HilbertForm d k) (y:HilbertForm d l) (z:HilbertForm d m) :
    shiftedVolumeBilin h M z x y=
      (fullVolume (gradeEmbed (WithLp.ofLp x)) (gradeEmbed (WithLp.ofLp y)) (gradeEmbed (WithLp.ofLp z))).re/M := by
  rw [fullVolume_grade h]
  rfl

theorem grade_power_slot_identity {n k l m:ℕ} (w:Form (2*n) 2) (h:ℕ)
    (h₁:k+(2*h+l)+m=2*n) (h₂:(2*h+k)+l+m=2*n)
    (M:ℝ) (x:HilbertForm (2*n) k) (y:HilbertForm (2*n) l) (z:HilbertForm (2*n) m) :
    shiftedVolumeBilin h₁ M z x (gradePowerCreate w h y)=
      shiftedVolumeBilin h₂ M z (gradePowerCreate w h x) y := by
  rw [shiftedVolumeBilin_apply,shiftedVolumeBilin_apply,gradePowerCreate_embed,gradePowerCreate_embed,
    fullVolume_power_move]

/-- The actual degree-shifted adjoint intertwining relation, before
the scalar normalization R_i and R_j. -/
theorem grade_power_slot_transfer {n k l m:ℕ} (w:Form (2*n) 2) (h:ℕ)
    (h₁:k+(2*h+l)+m=2*n) (h₂:(2*h+k)+l+m=2*n)
    (M:ℝ) (z:HilbertForm (2*n) m) :
    (bilinRiesz (shiftedVolumeBilin h₁ M z).flip).comp (gradePowerCreate w h)=
    (LinearMap.adjoint (gradePowerCreate w h)).comp (bilinRiesz (shiftedVolumeBilin h₂ M z).flip) :=
  slot_intertwiner _ _ _ _ (fun x y => grade_power_slot_identity w h h₁ h₂ M x y z)

/-- Exact shifted-degree quadratic transfer using the shifted maximum
bound. The latter is K_* in the paper after normalizing by F. -/
theorem grade_power_slot_transfer_quad {n k l m:ℕ} (w:Form (2*n) 2) (h:ℕ)
    (h₁:k+(2*h+l)+m=2*n) (h₂:(2*h+k)+l+m=2*n)
    (M K:ℝ) (hK:0≤K) (z:HilbertForm (2*n) m)
    (hB:∀ x y, |shiftedVolumeBilin h₂ M z x y|≤K*‖x‖*‖y‖)
    (x:HilbertForm (2*n) k) :
    ‖(LinearMap.adjoint (gradePowerCreate w h)) (bilinRiesz (shiftedVolumeBilin h₁ M z) x)‖^2≤
      K^2*‖gradePowerCreate w h x‖^2 :=
  slot_transfer_quad _ _ _ _ (fun x y => grade_power_slot_identity w h h₁ h₂ M x y z) K hK hB x

#print axioms grade_power_slot_transfer_quad
end YangEvenCuts
