import YangEvenCuts.TransportHeatSymbols
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

noncomputable def transportHeatRayCost (ρ W W₃ R T eps t K L:ℝ):ℝ:=
  transportGaussianCost^2*(transportBaseErr ρ W W₃ R T eps L+ρ*L*(2*Real.exp (-K^2/(4*t^2))))

theorem transportHeatRayCost_nonneg (ρ W W₃ R T eps t K L:ℝ) (hρ:0≤ρ) (hW:0≤W) (hW₃:0≤W₃)
    (hR:0≤R) (hT:0≤T) (hL:0≤L):0≤transportHeatRayCost ρ W W₃ R T eps t K L:=by
  unfold transportHeatRayCost
  have hh:=transportBaseErr_nonneg ρ W W₃ R T eps L hρ hW hW₃ hR hT hL
  positivity

section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρmax:ℝ}
attribute [local irreducible] transportGridRayError transportGridError transportGrid
theorem transportGrid_heat_ray_moment (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a d g t K σ τ corr:ℝ) (ha:a≠0) (hg:g≠0) (ht:0<t) (hK:0≤K) (he:0<eps)
    (hσ:0<σ) (hτ:0<τ) (haσ:a^2=σ^2) (hdτ:d^2+g^2=τ^2) (hρ:|corr|≤1/2)
    (hm₁:K*σ≤m₁) (hm₂:K*τ≤m₂) (i j:ℕ) (hij:i+j≤1) (k:Bool):
    let L₁:=transportMinL eps (t*σ)
    let L₂:=transportMinL eps (t*τ)
    let C:=transportHeatRayCost ρmax (if k then W₂ else W₁) W₃
      (if k then particleR n c else particleR n b) (particleR n e) eps t K (if k then L₂ else L₁)
    let E:=transportGridRayError w x y z b c e m₁ m₂ (transportGaussianWeighted (t*σ) (t*τ) corr i j) a d g t k
    ‖∫ p,E p ∂transportNormalProd‖≤L₁^i*L₂^j*C ∧
    ‖∫ p,transportCoord a d g k p • E p ∂transportNormalProd‖≤(if k then τ else σ)*(L₁^i*L₂^j*C):=by
  dsimp only
  obtain ⟨hR,hS⟩:=transport_heat_variance_scales a d g σ τ hσ hτ haσ hdτ
  have hm:K*Real.sqrt (transportVariance a d g k:ℝ)≤(if k then (m₂:ℝ) else (m₁:ℝ)):=by
    cases k
    · simpa only [hR,Bool.false_eq_true,if_false] using hm₁
    · simpa only [hS,if_true] using hm₂
  have h:=transportGridRay_expectations w x y z H (t*σ) (t*τ) corr a d g t K
    (mul_pos ht hσ) (mul_pos ht hτ) he hρ ha hg ht hK i j hij k hm
  dsimp only at h
  have hsig:Real.sqrt (transportVariance a d g k:ℝ)=(if k then τ else σ):=by cases k <;> assumption
  rw [hsig] at h
  constructor
  · exact h.1.trans_eq (by unfold transportHeatRayCost; ring)
  · exact h.2.trans_eq (by unfold transportHeatRayCost; ring)
end
end YangEvenCuts
