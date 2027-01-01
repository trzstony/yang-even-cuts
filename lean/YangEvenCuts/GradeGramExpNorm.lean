import YangEvenCuts.GradeGramD
import YangEvenCuts.GradeExponentialWeight

namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable local instance realHilbertGE (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gradeGramExp_embed {n k:ℕ} (w:Form (2*n) 2) (R u:ℝ) (x:HilbertForm (2*n) k) :
    gradeEmbed (WithLp.ofLp (gradeGramExp w R u x))=
      expGram (twoFormLower w) (u/Real.sqrt R) (gradeEmbed (WithLp.ofLp x)) := by
  unfold gradeGramExp expGram
  rw [gradeSpectral_embed]
  have h : (fun z:ℝ => Real.exp (u*(Real.sqrt z/Real.sqrt R)))=
      (fun z:ℝ => Real.exp (u/Real.sqrt R*Real.sqrt z)) := by
    funext z
    congr 1
    ring
  rw [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gradeGramExp_half_norm {n k:ℕ} (w:Form (2*n) 2) (R u:ℝ) (hR:0<R) (x:HilbertForm (2*n) k) :
    ‖gradeGramExp w R (u/2) x‖^2=‖gradeExpWeight w u R x‖^2 := by
  have h : (u/2)/Real.sqrt R=u/(2*Real.sqrt R) := by ring
  rw [hilbertForm_normSq,← gradeEmbed_norm,gradeGramExp_embed,h]
  have he : gradeExpWeight w u R x=expGram (twoFormLower w) (u/(2*Real.sqrt R)) (gradeEmbed (WithLp.ofLp x)) := rfl
  rw [he]

end YangEvenCuts
