import YangEvenCuts.GradeSpectralInvariant
import YangEvenCuts.GradePowerTransfer

/-! Spectral multipliers restricted to the true exterior grade.
The real operator D is obtained from the physical Gram square root. -/
namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertGD (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteHilbertGD (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

noncomputable def gradeSpectral {n k:ℕ} (w:Form (2*n) 2) (f:ℝ→ℝ) :
    HilbertForm (2*n) k →ₗ[ℝ] HilbertForm (2*n) k where
  toFun x := WithLp.toLp 2 fun S =>
    spectralDiag (twoFormLower w) f (gradeEmbed (WithLp.ofLp x)) S.val
  map_add' x y := by
    ext S
    change spectralDiag (twoFormLower w) f (gradeEmbed (WithLp.ofLp (x+y))) S.val=_
    rw [WithLp.ofLp_add,gradeEmbed_add,map_add]
    rfl
  map_smul' a x := by
    ext S
    change spectralDiag (twoFormLower w) f (gradeEmbed ((a:ℂ) • WithLp.ofLp x)) S.val=
      (a:ℂ)*spectralDiag (twoFormLower w) f (gradeEmbed (WithLp.ofLp x)) S.val
    rw [gradeEmbed_smul,map_smul]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gradeSpectral_embed {n k:ℕ} (w:Form (2*n) 2) (f:ℝ→ℝ) (x:HilbertForm (2*n) k) :
    gradeEmbed (WithLp.ofLp (gradeSpectral w f x))=
      spectralDiag (twoFormLower w) f (gradeEmbed (WithLp.ofLp x)) := by
  simp only [gradeSpectral,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp]
  exact grade_spectral_invariant w f (WithLp.ofLp x)

theorem gradeEmbed_hilbert_inner {d k:ℕ} (x y:HilbertForm d k) :
    Inner.inner ℂ (gradeEmbed (WithLp.ofLp x)) (gradeEmbed (WithLp.ofLp y))=Inner.inner ℂ x y := by
  rw [gradeEmbed_inner]
  simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,inner]
  apply Finset.sum_congr rfl; intro I _; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gradeSpectral_symmetric {n k:ℕ} (w:Form (2*n) 2) (f:ℝ→ℝ) :
    (gradeSpectral (k:=k) w f).IsSymmetric := by
  intro x y
  change (Inner.inner ℂ (gradeSpectral w f x) y).re=(Inner.inner ℂ x (gradeSpectral w f y)).re
  rw [← gradeEmbed_hilbert_inner,← gradeEmbed_hilbert_inner,gradeSpectral_embed,gradeSpectral_embed,spectralDiag_inner]

noncomputable def gradeGramD {n k:ℕ} (w:Form (2*n) 2) (R:ℝ) :
    HilbertForm (2*n) k →ₗ[ℝ] HilbertForm (2*n) k :=
  gradeSpectral w (fun z => Real.sqrt z/Real.sqrt R)

noncomputable def gradeGramExp {n k:ℕ} (w:Form (2*n) 2) (R u:ℝ) :
    HilbertForm (2*n) k →ₗ[ℝ] HilbertForm (2*n) k :=
  gradeSpectral w (fun z => Real.exp (u*(Real.sqrt z/Real.sqrt R)))

theorem gradeGramD_symmetric {n k:ℕ} (w:Form (2*n) 2) (R:ℝ) :
    (gradeGramD (k:=k) w R).IsSymmetric := gradeSpectral_symmetric _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gradeGramD_exp_eigen {n k:ℕ} (w:Form (2*n) 2) (R u a:ℝ)
    (x:HilbertForm (2*n) k) (h:gradeGramD w R x=a • x) :
    gradeGramExp w R u x=Real.exp (u*a) • x := by
  apply WithLp.ofLp_injective
  apply gradeEmbed_injective
  have hh := congrArg (fun v:HilbertForm (2*n) k => gradeEmbed (WithLp.ofLp v)) h
  change gradeEmbed (WithLp.ofLp (gradeSpectral w (fun z => Real.sqrt z/Real.sqrt R) x))=
    gradeEmbed ((a:ℂ) • WithLp.ofLp x) at hh
  rw [gradeSpectral_embed,gradeEmbed_smul] at hh
  change gradeEmbed (WithLp.ofLp (gradeSpectral w (fun z => Real.exp (u*(Real.sqrt z/Real.sqrt R))) x))=
    gradeEmbed ((Real.exp (u*a):ℂ) • WithLp.ofLp x)
  rw [gradeSpectral_embed,gradeEmbed_smul]
  let A := twoFormLower w
  let v := gradeEmbed (WithLp.ofLp x)
  apply (gramBasis A).repr.injective
  ext i
  have he := congrArg (fun y:PlaneFock n => (gramBasis A).repr y i) hh
  rw [spectralDiag_repr,map_smul,PiLp.smul_apply,smul_eq_mul] at he
  change ((Real.sqrt (gramEigenvalues A i+1)/Real.sqrt R:ℝ):ℂ)*(gramBasis A).repr v i=
    (a:ℂ)*(gramBasis A).repr v i at he
  rw [spectralDiag_repr,map_smul,PiLp.smul_apply,smul_eq_mul]
  by_cases hv : (gramBasis A).repr v i=0
  · rw [hv,mul_zero,mul_zero]
  · have hval : Real.sqrt (gramEigenvalues A i+1)/Real.sqrt R=a :=
      Complex.ofReal_injective (mul_right_cancel₀ hv he)
    change (Real.exp (u*(Real.sqrt (gramEigenvalues A i+1)/Real.sqrt R)):ℂ)*(gramBasis A).repr v i=
      (Real.exp (u*a):ℂ)*(gramBasis A).repr v i
    rw [hval]

end YangEvenCuts
