import YangEvenCuts.TransportRayIntegral
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 400000
theorem transport_scaled_stein (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hA:0≤A) (hb:∀ p,‖F p‖≤A) (a b c z:ℝ) (ha:a≠0) (hc:c≠0) (hz:z≠0):
    let T:=transportTriangular a b c
    let D₁:=∫ p,fderiv ℝ F (z • T p) (1,0) ∂transportNormalProd
    let D₂:=∫ p,fderiv ℝ F (z • T p) (0,1) ∂transportNormalProd
    (∫ p,(T p).1 • F (z • T p) ∂transportNormalProd)=z • (a^2 • D₁+(a*b) • D₂) ∧
    (∫ p,(T p).2 • F (z • T p) ∂transportNormalProd)=z • ((a*b) • D₁+(b^2+c^2) • D₂):=by
  dsimp only
  have H:=transport_stein_triangular F K hF A hA hb (z*a) (z*b) (z*c) (mul_ne_zero hz ha) (mul_ne_zero hz hc)
  dsimp only at H
  simp_rw [←transportTriangular_scale] at H
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,integral_smul] at H
  constructor
  · apply (smul_right_injective ℂ hz)
    dsimp only
    rw [H.1]
    simp only [smul_add,smul_smul,Complex.real_smul]
    push_cast
    ring
  · apply (smul_right_injective ℂ hz)
    dsimp only
    rw [H.2]
    simp only [smul_add,smul_smul,Complex.real_smul]
    push_cast
    ring
end YangEvenCuts
