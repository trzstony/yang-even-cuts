import YangEvenCuts.WeightedGradeHessian
import YangEvenCuts.RankOneMoments

namespace YangEvenCuts

/-- The genuine square-root exponential weight on an exterior grade,
viewed in the full Fock space; no restriction of spectral functions
to a non-invariant subspace is assumed. -/
noncomputable def gradeExpWeight {n k:ℕ} (w:Form (2*n) 2) (u R:ℝ) :
    HilbertForm (2*n) k →ₗ[ℝ] PlaneFock n where
  toFun x := expGram (twoFormLower w) (u/(2*Real.sqrt R)) (gradeEmbed (WithLp.ofLp x))
  map_add' x y := by rw [WithLp.ofLp_add,gradeEmbed_add,map_add]
  map_smul' a x := by
    change expGram (twoFormLower w) (u/(2*Real.sqrt R)) (gradeEmbed ((a:ℂ) • WithLp.ofLp x))=
      (a:ℂ) • expGram (twoFormLower w) (u/(2*Real.sqrt R)) (gradeEmbed (WithLp.ofLp x))
    rw [gradeEmbed_smul,map_smul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gradeExpWeight_normSq {n k:ℕ} (w:Form (2*n) 2) (u R:ℝ) (hR:0<R) (x:HilbertForm (2*n) k) :
    ‖gradeExpWeight w u R x‖^2=
      expGramQuad (twoFormLower w) (gradeEmbed (WithLp.ofLp x)) (u/Real.sqrt R) := by
  have he : gradeExpWeight w u R x=expGram (twoFormLower w) (u/(2*Real.sqrt R)) (gradeEmbed (WithLp.ofLp x)) := rfl
  have h : 2*(u/(2*Real.sqrt R))=u/Real.sqrt R := by field_simp
  have hh : ‖expGram (twoFormLower w) (u/(2*Real.sqrt R)) (gradeEmbed (WithLp.ofLp x))‖^2=
      expGramQuad (twoFormLower w) (gradeEmbed (WithLp.ofLp x)) (2*(u/(2*Real.sqrt R))) :=
    expGram_norm_sq (twoFormLower w) (gradeEmbed (WithLp.ofLp x)) (u/(2*Real.sqrt R))
  rw [h] at hh
  rw [he]
  exact hh

end YangEvenCuts
