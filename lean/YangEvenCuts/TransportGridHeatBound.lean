import YangEvenCuts.TransportHeatMoment
import YangEvenCuts.TransportGridHeatFormula
import YangEvenCuts.TransportHeatNormCombine
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρmax:ℝ}
attribute [local irreducible] transportGridRayError transportGridError transportGridHeatError transportGrid transportGridCoeff transportGridInterpolant transportGridCoeffInterp
theorem transportGridHeatError_bound (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a d g t K σ τ corr:ℝ) (ha:a≠0) (hg:g≠0) (ht:0<t) (hK:0≤K) (he:0<eps)
    (hσ:0<σ) (hτ:0<τ) (haσ:a^2=σ^2) (hdτ:d^2+g^2=τ^2) (hc:a*d=corr*σ*τ) (hρ:|corr|≤1/2)
    (hm₁:K*σ≤m₁) (hm₂:K*τ≤m₂):
    let L₁:=transportMinL eps (t*σ)
    let L₂:=transportMinL eps (t*τ)
    let B₁:=transportBaseErr ρmax W₁ W₃ (particleR n b) (particleR n e) eps L₁
    let B₂:=transportBaseErr ρmax W₂ W₃ (particleR n c) (particleR n e) eps L₂
    let δ:=2*Real.exp (-K^2/(4*t^2))
    let A₁:=transportGaussianCost^2*(B₁+ρmax*L₁*δ)
    let A₂:=transportGaussianCost^2*(B₂+ρmax*L₂*δ)
    ‖transportGridHeatError w x y z b c e m₁ m₂ a d g t‖≤
      (1+2*transportDerivativeCost)*(σ*A₁+τ*A₂):=by
  dsimp only
  let L₁:=transportMinL eps (t*σ)
  let L₂:=transportMinL eps (t*τ)
  let C₁:=transportHeatRayCost ρmax W₁ W₃ (particleR n b) (particleR n e) eps t K L₁
  let C₂:=transportHeatRayCost ρmax W₂ W₃ (particleR n c) (particleR n e) eps t K L₂
  change ‖transportGridHeatError w x y z b c e m₁ m₂ a d g t‖≤(1+2*transportDerivativeCost)*(σ*C₁+τ*C₂)
  let f:=transportHeatSymbol (a^2) (d^2+g^2) (a*d) t
  let E:=fun (k:Bool) (h:TransportSymbol)=>transportGridRayError w x y z b c e m₁ m₂ h a d g t k
  have ⟨hf,hf₁,hf₂⟩:=transport_heat_scaled_symbols a d g t σ τ corr hσ hτ haσ hdτ hc
  change f=transportGaussianWeighted (t*σ) (t*τ) corr 0 0 at hf
  change (fun q:ℝ×ℝ=>(q.1:ℂ)*f q)=transportGaussianWeighted (t*σ) (t*τ) corr 1 0 at hf₁
  change (fun q:ℝ×ℝ=>(q.2:ℂ)*f q)=transportGaussianWeighted (t*σ) (t*τ) corr 0 1 at hf₂
  have hh:=transportGrid_heat_ray_moment w x y z H a d g t K σ τ corr ha hg ht hK he hσ hτ haσ hdτ hρ hm₁ hm₂
  have hW₁:‖∫ p,transportCoord a d g false p • E false f p ∂transportNormalProd‖≤σ*C₁:=by
    rw [hf]
    have h:=(hh 0 0 (by omega) false).2
    simpa only [pow_zero,one_mul,Bool.false_eq_true,if_false] using h
  have hW₂:‖∫ p,transportCoord a d g true p • E true f p ∂transportNormalProd‖≤τ*C₂:=by
    rw [hf]
    have h:=(hh 0 0 (by omega) true).2
    simpa only [pow_zero,one_mul,if_true] using h
  have h11:‖∫ p,E false (fun q=>(q.1:ℂ)*f q) p ∂transportNormalProd‖≤L₁*C₁:=by
    rw [hf₁]
    have h:=(hh 1 0 (by omega) false).1
    simpa only [pow_zero,pow_one,mul_one,Bool.false_eq_true,if_false] using h
  have h12:‖∫ p,E true (fun q=>(q.1:ℂ)*f q) p ∂transportNormalProd‖≤L₁*C₂:=by
    rw [hf₁]
    have h:=(hh 1 0 (by omega) true).1
    simpa only [pow_zero,pow_one,mul_one,if_true] using h
  have h21:‖∫ p,E false (fun q=>(q.2:ℂ)*f q) p ∂transportNormalProd‖≤L₂*C₁:=by
    rw [hf₂]
    have h:=(hh 0 1 (by omega) false).1
    simpa only [pow_zero,pow_one,one_mul,Bool.false_eq_true,if_false] using h
  have h22:‖∫ p,E true (fun q=>(q.2:ℂ)*f q) p ∂transportNormalProd‖≤L₂*C₂:=by
    rw [hf₂]
    have h:=(hh 0 1 (by omega) true).1
    simpa only [pow_zero,pow_one,one_mul,if_true] using h
  have hL₁:=transportMinL_nonneg eps (t*σ) he (mul_pos ht hσ)
  have hL₂:=transportMinL_nonneg eps (t*τ) he (mul_pos ht hτ)
  have hC₁:0≤C₁:=transportHeatRayCost_nonneg ρmax W₁ W₃ (particleR n b) (particleR n e) eps t K L₁ H.hρ
    (by linarith [H.window.hwb.hW]) (by linarith [H.window.hwe.hW])
    (transport_particleR_min H.window.hb H.window.hbn).1.le (transport_particleR_min H.window.he H.window.hen).1.le hL₁
  have hC₂:0≤C₂:=transportHeatRayCost_nonneg ρmax W₂ W₃ (particleR n c) (particleR n e) eps t K L₂ H.hρ
    (by linarith [H.window.hwc.hW]) (by linarith [H.window.hwe.hW])
    (transport_particleR_min H.window.hc H.window.hcn).1.le (transport_particleR_min H.window.he H.window.hen).1.le hL₂
  have hC:|a*d|≤σ*τ:=by
    rw [hc,abs_mul,abs_mul,abs_of_pos hσ,abs_of_pos hτ]
    nlinarith [mul_le_mul_of_nonneg_right hρ (mul_pos hσ hτ).le]
  rw [transportGridHeatError_ray_formula]
  exact transport_heat_norm_combine _ _ _ _ _ _ a d g t σ τ L₁ L₂ C₁ C₂ ht hσ hτ haσ hdτ hC hL₁ hL₂ hC₁ hC₂
    hW₁ hW₂ h11 h12 h21 h22 (transportMinL_scale eps t σ he ht hσ) (transportMinL_scale eps t τ he ht hτ)
end
end YangEvenCuts
