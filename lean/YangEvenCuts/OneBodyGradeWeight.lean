import YangEvenCuts.EnvelopeEndpoint
import YangEvenCuts.GradeGramD
import YangEvenCuts.OneBodyParameters

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
noncomputable local instance realOneBodyHilbert (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal
local instance finiteOneBodyHilbert (d k:ℕ) : FiniteDimensional ℝ (HilbertForm d k) :=
  FiniteDimensional.trans ℝ ℂ (HilbertForm d k)

noncomputable def gradeWeightedHilbert {d k:ℕ} (b:Fin d→ℝ) (x:HilbertForm d k) : HilbertForm d k :=
  WithLp.toLp 2 (weightGrade b (WithLp.ofLp x))

theorem gradeWeightedHilbert_embed {d k:ℕ} (b:Fin d→ℝ) (x:HilbertForm d k) :
    gradeEmbed (WithLp.ofLp (gradeWeightedHilbert b x))=fockD b (gradeEmbed (WithLp.ofLp x)) :=
  weightGrade_embed b (WithLp.ofLp x)

theorem gradeWeightedHilbert_apply {d k:ℕ} (b:Fin d→ℝ) (x:HilbertForm d k) (I:DetIndex d k) :
    gradeWeightedHilbert b x I=fockWeight b I.val*x I := rfl

theorem gradeWeightedHilbert_norm {d k:ℕ} (b:Fin d→ℝ) (x:HilbertForm d k) :
    ‖gradeWeightedHilbert b x‖^2=∑ I:DetIndex d k,‖fockWeight b I.val‖^2*‖x I‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,gradeWeightedHilbert_apply,norm_mul,mul_pow]

theorem gradeWeightedHilbert_self_inner {d k:ℕ} (b:Fin d→ℝ) (x:HilbertForm d k) :
    ⟪x,gradeWeightedHilbert b (gradeWeightedHilbert b x)⟫_ℝ=‖gradeWeightedHilbert b x‖^2 := by
  rw [← real_inner_self_eq_norm_sq (gradeWeightedHilbert b x)]
  change (Inner.inner ℂ x (gradeWeightedHilbert b (gradeWeightedHilbert b x))).re=
    (Inner.inner ℂ (gradeWeightedHilbert b x) (gradeWeightedHilbert b x)).re
  rw [← gradeEmbed_hilbert_inner,← gradeEmbed_hilbert_inner]
  simp only [gradeWeightedHilbert_embed]
  have he : ⟪gradeEmbed (WithLp.ofLp x),fockD b (fockD b (gradeEmbed (WithLp.ofLp x)))⟫_ℂ =
      ⟪fockD b (gradeEmbed (WithLp.ofLp x)),fockD b (gradeEmbed (WithLp.ofLp x))⟫_ℂ := by
    nth_rw 1 [← fockD_star b]
    rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  rw [he]

end YangEvenCuts
