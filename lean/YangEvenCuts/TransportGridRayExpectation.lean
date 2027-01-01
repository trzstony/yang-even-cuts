import YangEvenCuts.TransportGridRayBound
import YangEvenCuts.TransportErrorExpectation
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρmax:ℝ}
attribute [local irreducible] transportGridRayError
theorem transportGridRay_expectations (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (u v ρ a d g t K:ℝ) (hu:0<u) (hv:0<v) (he:0<eps) (hρ:|ρ|≤1/2)
    (ha:a≠0) (hg:g≠0) (ht:0<t) (hK:0≤K) (i j:ℕ) (hij:i+j≤1) (k:Bool)
    (hm:K*Real.sqrt (transportVariance a d g k:ℝ)≤(if k then (m₂:ℝ) else (m₁:ℝ))):
    let L₁:=transportMinL eps u
    let L₂:=transportMinL eps v
    let L:=if k then L₂ else L₁
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let B:=transportBaseErr ρmax (if k then W₂ else W₁) W₃ (if k then particleR n c else particleR n b) (particleR n e) eps L
    let δ:=2*Real.exp (-K^2/(4*t^2))
    let E:=transportGridRayError w x y z b c e m₁ m₂ (transportGaussianWeighted u v ρ i j) a d g t k
    ‖∫ p,E p ∂transportNormalProd‖≤M*(B+ρmax*L*δ) ∧
    ‖∫ p,transportCoord a d g k p • E p ∂transportNormalProd‖≤
      Real.sqrt (transportVariance a d g k:ℝ)*M*(B+ρmax*L*δ):=by
  dsimp only
  let L₁:=transportMinL eps u
  let L₂:=transportMinL eps v
  let L:=if k then L₂ else L₁
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let B:=transportBaseErr ρmax (if k then W₂ else W₁) W₃ (if k then particleR n c else particleR n b) (particleR n e) eps L
  let δ:=2*Real.exp (-K^2/(4*t^2))
  let E:=transportGridRayError w x y z b c e m₁ m₂ (transportGaussianWeighted u v ρ i j) a d g t k
  let s:=transportTailSet a d g t K k
  have hL₁:=transportMinL_nonneg eps u he hu
  have hL₂:=transportMinL_nonneg eps v he hv
  have hL:0≤L:=by cases k <;> assumption
  have hM:0≤M:=by unfold M; positivity
  have hB:0≤B:=by
    cases k
    · change 0≤transportBaseErr ρmax W₁ W₃ (particleR n b) (particleR n e) eps L₁
      exact transportBaseErr_nonneg _ _ _ _ _ _ _ H.hρ (by linarith [H.window.hwb.hW]) (by linarith [H.window.hwe.hW])
        (transport_particleR_min H.window.hb H.window.hbn).1.le (transport_particleR_min H.window.he H.window.hen).1.le hL₁
    · change 0≤transportBaseErr ρmax W₂ W₃ (particleR n c) (particleR n e) eps L₂
      exact transportBaseErr_nonneg _ _ _ _ _ _ _ H.hρ (by linarith [H.window.hwc.hW]) (by linarith [H.window.hwe.hW])
        (transport_particleR_min H.window.hc H.window.hcn).1.le (transport_particleR_min H.window.he H.window.hen).1.le hL₂
  have hV:0<transportVariance a d g k:=by
    cases k
    · change (0:ℝ)<a^2
      exact sq_pos_of_ne_zero ha
    · change (0:ℝ)<d^2+g^2
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hg)
  have hEm:AEStronglyMeasurable E transportNormalProd:=transportGridRayError_measurable w x y z b c e m₁ m₂ H.window.hm₁ H.window.hm₂ _ a d g t ha hg ht.ne' k
  have heB:=transportGridRay_error_ae w x y z H u v ρ a d g t K hu hv he hρ ha hg ht i j hij k hm
  exact ⟨transport_error_expectation E hEm s (transportTailSet_measurable a d g t K k)
      M B (ρmax*L) δ hM hB (mul_nonneg H.hρ hL) (transportTailSet_prob_relaxed a d g t K k ht hK hV) heB,
    transport_error_weighted_expectation _ (transportCoord_integrable a d g k) E hEm s (transportTailSet_measurable a d g t K k)
      M B (ρmax*L) _ δ hM hB (mul_nonneg H.hρ hL) (transportCoord_abs_integral a d g k hV)
      (transportCoord_tail_abs_integral a d g t K k ht hK hV) heB⟩
end
end YangEvenCuts
