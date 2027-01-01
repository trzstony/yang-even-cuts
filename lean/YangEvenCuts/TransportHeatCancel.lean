import YangEvenCuts.TransportRayError
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 500000
theorem transport_heat_cancel_scalar (a b c z v₁ v₂:ℝ) (M D₁ D₂ X₁ X₂ Q₁ Q₂:ℂ)
    (h₁:X₁=z • (a^2 • D₁+(a*b) • D₂))
    (h₂:X₂=z • ((a*b) • D₁+(b^2+c^2) • D₂)):
    Q₁+Q₂- (z*transportCovQuadratic (a^2) (b^2+c^2) (a*b) (v₁,v₂)) • M=
      (Q₁+v₁ • X₁)+(Q₂+v₂ • X₂)-
      z • ((a^2*v₁+a*b*v₂) • (D₁+v₁ • M)+(a*b*v₁+(b^2+c^2)*v₂) • (D₂+v₂ • M)):=by
  rw [h₁,h₂]
  unfold transportCovQuadratic
  simp only [Complex.real_smul,Prod.fst,Prod.snd]
  push_cast
  ring

theorem transport_ray_error_integral (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hb:∀ p,‖F p‖≤A) (a b c z:ℝ) (v:ℝ×ℝ) (k:Bool):
    let T:=transportTriangular a b c
    (∫ p,transportRayError F v (T p) z k ∂transportNormalProd)=
      (∫ p,fderiv ℝ F (z • T p) (if k then (0,1) else (1,0)) ∂transportNormalProd)+
        (if k then v.2 else v.1) • (∫ p,F (z • T p) ∂transportNormalProd):=by
  dsimp only
  let T:=transportTriangular a b c
  have hF₀:=transport_ray_value_integrable F K hF A hb a b c z
  have hD:=transport_ray_fderiv_integrable F K hF a b c z k
  have he:(fun p=>transportRayError F v (T p) z k)=(fun p=>fderiv ℝ F (z • T p) (if k then (0,1) else (1,0))+
      (if k then v.2 else v.1) • F (z • T p)):=by funext p; cases k <;> rfl
  rw [he]
  change (∫ p, (fun p=>fderiv ℝ F (z • T p) (if k then (0,1) else (1,0))) p+
    ((if k then v.2 else v.1) • (fun p=>F (z • T p))) p ∂transportNormalProd)=_
  rw [integral_add hD (hF₀.smul _)]
  simp only [Pi.smul_apply,integral_smul]

theorem transport_ray_error_weighted_integral (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hb:∀ p,‖F p‖≤A) (a b c z:ℝ) (v:ℝ×ℝ) (k:Bool):
    let T:=transportTriangular a b c
    let X:=fun p=>if k then (T p).2 else (T p).1
    (∫ p,X p • transportRayError F v (T p) z k ∂transportNormalProd)=
      (∫ p,X p • fderiv ℝ F (z • T p) (if k then (0,1) else (1,0)) ∂transportNormalProd)+
        (if k then v.2 else v.1) • (∫ p,X p • F (z • T p) ∂transportNormalProd):=by
  dsimp only
  let T:=transportTriangular a b c
  let X:=fun p=>if k then (T p).2 else (T p).1
  have hF₀:=transport_ray_weighted_integrable F K hF A hb a b c z k
  have hD:=transport_ray_weighted_fderiv_integrable F K hF a b c z k k
  have he:(fun p=>X p • transportRayError F v (T p) z k)=(fun p=>X p • fderiv ℝ F (z • T p) (if k then (0,1) else (1,0))+
      (if k then v.2 else v.1) • X p • F (z • T p)):=by
    funext p
    cases k <;> simp only [transportRayError,Bool.false_eq_true,if_false,if_true,smul_add,smul_smul] <;> rw [mul_comm (X p)]
  rw [he]
  change (∫ p,(fun p=>X p • fderiv ℝ F (z • T p) (if k then (0,1) else (1,0))) p+
    ((if k then v.2 else v.1) • (fun p=>X p • F (z • T p))) p ∂transportNormalProd)=_
  rw [integral_add hD (hF₀.smul _)]
  simp only [Pi.smul_apply,integral_smul]
end YangEvenCuts
