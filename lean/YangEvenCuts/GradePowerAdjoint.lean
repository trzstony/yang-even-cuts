import YangEvenCuts.GradePowerTransfer
import YangEvenCuts.TwoFormGradeOperators

/-! The shifted-grade real adjoint is the actual complex Fock
annihilation power under the isometric grade embedding. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realGradeHilbertAdj (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance realGradeHilbertAdjFinite (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

theorem twoForm_lower_power_grade {n k:ℕ} (w:Form (2*n) 2) (h:ℕ)
    (v:Form (2*n) (2*h+k)) :
    ∃ x:Form (2*n) k, ((twoFormLower w)^h) (gradeEmbed v)=gradeEmbed x := by
  induction h with
  | zero =>
    exact ⟨regrade (by omega) v,by rw [pow_zero,one_apply_eq_self,gradeEmbed_regrade]⟩
  | succ h ih =>
    let v' : Form (2*n) ((2*h+k)+2) := regrade (by omega) v
    have he : gradeEmbed v'=gradeEmbed v := gradeEmbed_regrade _ _
    rw [pow_succ,mul_apply_eq_comp,← he,← contractGrade_embed]
    exact ih (contractGrade w v')

theorem gradePowerAdjoint_embed {n k:ℕ} (w:Form (2*n) 2) (h:ℕ)
    (v:HilbertForm (2*n) (2*h+k)) :
    gradeEmbed (WithLp.ofLp ((LinearMap.adjoint (gradePowerCreate w (k:=k) h)) v))=
      ((twoFormLower w)^h) (gradeEmbed (WithLp.ofLp v)) := by
  obtain ⟨x,hx⟩ := twoForm_lower_power_grade w h (WithLp.ofLp v)
  rw [hx]
  have he : (LinearMap.adjoint (gradePowerCreate w (k:=k) h)) v=WithLp.toLp 2 x := by
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left]
    change (Inner.inner ℂ v (gradePowerCreate w h y)).re =
      (Inner.inner ℂ (WithLp.toLp 2 x : HilbertForm (2*n) k) y).re
    have h₁ : Inner.inner ℂ v (gradePowerCreate w h y)=
      Inner.inner ℂ (gradeEmbed (WithLp.ofLp v)) (gradeEmbed (WithLp.ofLp (gradePowerCreate w h y))) := by
      rw [gradeEmbed_inner]
      simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,inner]
      apply Finset.sum_congr rfl; intro I _; ring
    have h₂ : Inner.inner ℂ (WithLp.toLp 2 x : HilbertForm (2*n) k) y=
      Inner.inner ℂ (gradeEmbed x) (gradeEmbed (WithLp.ofLp y)) := by
      rw [gradeEmbed_inner]
      simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,inner]
      apply Finset.sum_congr rfl; intro I _; ring
    rw [h₁,h₂,gradePowerCreate_embed,← hx,← star_pow,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  rw [he]

theorem gradePowerCreate_norm {n k:ℕ} (w:Form (2*n) 2) (h:ℕ) (x:HilbertForm (2*n) k) :
    ‖gradePowerCreate w h x‖^2=‖((star (twoFormLower w))^h) (gradeEmbed (WithLp.ofLp x))‖^2 := by
  rw [hilbertForm_normSq,← gradeEmbed_norm,gradePowerCreate_embed]

theorem gradePowerAdjoint_norm {n k:ℕ} (w:Form (2*n) 2) (h:ℕ)
    (v:HilbertForm (2*n) (2*h+k)) :
    ‖(LinearMap.adjoint (gradePowerCreate w (k:=k) h)) v‖^2=
      ‖((twoFormLower w)^h) (gradeEmbed (WithLp.ofLp v))‖^2 := by
  rw [hilbertForm_normSq,← gradeEmbed_norm,gradePowerAdjoint_embed]

end YangEvenCuts
