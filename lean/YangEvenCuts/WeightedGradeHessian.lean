import YangEvenCuts.HessianOperator
import YangEvenCuts.WeightedHessian
import YangEvenCuts.PhysicalOrderTransfer

/-! Weighted Hessian estimates when each slot embeds into a larger
Hilbert space before its exponential is applied. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {U V W E₁ E₂ E₃:Type*}
 [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
 [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
 [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
 [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
 [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

noncomputable def embedWeightNorm (D₁:U→ₗ[ℝ] E₁) (D₂:V→ₗ[ℝ] E₂) (D₃:W→ₗ[ℝ] E₃)
    (p:RealThreeSum U V W) : ℝ :=
  ‖D₁ p.fst‖^2+‖D₂ p.snd.fst‖^2+‖D₃ p.snd.snd‖^2

theorem blockHessian_embed_weighted (B:RealTrilinear U V W) (x:U) (y:V) (z:W)
    (D₁:U→ₗ[ℝ] E₁) (D₂:V→ₗ[ℝ] E₂) (D₃:W→ₗ[ℝ] E₃) (C:ℝ)
    (h12:∀ v, ‖D₁ (bilinRiesz (slot12 B z).flip v)‖^2≤C*‖D₂ v‖^2)
    (h13:∀ w, ‖D₁ (bilinRiesz (slot13 B y).flip w)‖^2≤C*‖D₃ w‖^2)
    (h21:∀ u, ‖D₂ (bilinRiesz (slot12 B z) u)‖^2≤C*‖D₁ u‖^2)
    (h23:∀ w, ‖D₂ (bilinRiesz (slot23 B x).flip w)‖^2≤C*‖D₃ w‖^2)
    (h31:∀ u, ‖D₃ (bilinRiesz (slot13 B y) u)‖^2≤C*‖D₁ u‖^2)
    (h32:∀ v, ‖D₃ (bilinRiesz (slot23 B x) v)‖^2≤C*‖D₂ v‖^2)
    (p:RealThreeSum U V W) :
    embedWeightNorm D₁ D₂ D₃ (blockHessian B x y z p)≤C*embedWeightNorm D₁ D₂ D₃ p := by
  change ‖D₁ ((1/2:ℝ) • (bilinRiesz (slot12 B z).flip p.snd.fst+bilinRiesz (slot13 B y).flip p.snd.snd))‖^2+
    ‖D₂ ((1/2:ℝ) • (bilinRiesz (slot12 B z) p.fst+bilinRiesz (slot23 B x).flip p.snd.snd))‖^2+
    ‖D₃ ((1/2:ℝ) • (bilinRiesz (slot13 B y) p.fst+bilinRiesz (slot23 B x) p.snd.fst))‖^2 ≤
    C*(‖D₁ p.fst‖^2+‖D₂ p.snd.fst‖^2+‖D₃ p.snd.snd‖^2)
  simp only [map_smul,map_add]
  linarith [half_pair_sq (D₁ (bilinRiesz (slot12 B z).flip p.snd.fst)) (D₁ (bilinRiesz (slot13 B y).flip p.snd.snd)),
    half_pair_sq (D₂ (bilinRiesz (slot12 B z) p.fst)) (D₂ (bilinRiesz (slot23 B x).flip p.snd.snd)),
    half_pair_sq (D₃ (bilinRiesz (slot13 B y) p.fst)) (D₃ (bilinRiesz (slot23 B x) p.snd.fst)),
    h12 p.snd.fst,h13 p.snd.snd,h21 p.fst,h23 p.snd.snd,h31 p.fst,h32 p.snd.fst]

end
end YangEvenCuts
