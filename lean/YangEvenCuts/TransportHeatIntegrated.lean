import YangEvenCuts.TransportGridHeatBound
import YangEvenCuts.TransportHeatEnvelope
import YangEvenCuts.TransportGridHeatZero
import YangEvenCuts.TransportFTCBound
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace Interval
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρmax:ℝ}

theorem transportGrid_heat_envelope (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a d g t K σ τ υ corr:ℝ) (ha:a≠0) (hg:g≠0) (ht:0<t) (hK:0≤K) (he:0<eps) (he1:eps≤1)
    (hσ:0<σ) (hτ:0<τ) (hσυ:σ≤υ) (hτυ:τ≤υ)
    (hR:particleR n b=σ^2) (hS:particleR n c=τ^2) (hT:particleR n e=υ^2)
    (hW₁:W₁=12*K*σ) (hW₂:W₂=12*K*τ) (hW₃:W₃=12*K*υ)
    (haσ:a^2=σ^2) (hdτ:d^2+g^2=τ^2) (hc:a*d=corr*σ*τ) (hρ:|corr|≤1/2)
    (hm₁:K*σ≤m₁) (hm₂:K*τ≤m₂):
    ‖transportGridHeatError w x y z b c e m₁ m₂ a d g t‖≤
      transportHeatEnvelope ρmax K eps σ τ t:=by
  let L₁:=transportMinL eps (t*σ)
  let L₂:=transportMinL eps (t*τ)
  let B₁:=transportBaseErr ρmax W₁ W₃ (particleR n b) (particleR n e) eps L₁
  let B₂:=transportBaseErr ρmax W₂ W₃ (particleR n c) (particleR n e) eps L₂
  let δ:=2*Real.exp (-K^2/(4*t^2))
  let A₁:=transportGaussianCost^2*(B₁+ρmax*L₁*δ)
  let A₂:=transportGaussianCost^2*(B₂+ρmax*L₂*δ)
  have hh:=transportGridHeatError_bound w x y z H a d g t K σ τ corr ha hg ht hK he hσ hτ haσ hdτ hc hρ hm₁ hm₂
  change ‖_‖≤(1+2*transportDerivativeCost)*(σ*A₁+τ*A₂) at hh
  have hL₁:=transportMinL_nonneg eps (t*σ) he (mul_pos ht hσ)
  have hL₂:=transportMinL_nonneg eps (t*τ) he (mul_pos ht hτ)
  have hD₁:=transportMinL_le eps (t*σ) he he1 (mul_pos ht hσ)
  have hD₂:=transportMinL_le eps (t*τ) he he1 (mul_pos ht hτ)
  have hB₁:σ*B₁≤ρmax*(18048*K*Real.sqrt eps*(1+transportDerivativeCost)+
      2*σ*L₁^2*Real.exp transportDerivativeCost):=by
    unfold B₁
    rw [hR,hT,hW₁,hW₃]
    exact transport_baseErr_scaled ρmax K eps σ υ L₁ H.hρ hK he hσ hσυ hL₁ hD₁
  have hB₂:τ*B₂≤ρmax*(18048*K*Real.sqrt eps*(1+transportDerivativeCost)+
      2*τ*L₂^2*Real.exp transportDerivativeCost):=by
    unfold B₂
    rw [hS,hT,hW₂,hW₃]
    exact transport_baseErr_scaled ρmax K eps τ υ L₂ H.hρ hK he hτ hτυ hL₂ hD₂
  have hL₁eq:L₁=transportDerivativeCost*transportScale eps σ t:=by
    unfold L₁ transportMinL
    rw [transportScale_eq_min he hσ ht]
  have hL₂eq:L₂=transportDerivativeCost*transportScale eps τ t:=by
    unfold L₂ transportMinL
    rw [transportScale_eq_min he hτ ht]
  apply hh.trans
  unfold A₁ A₂ transportHeatEnvelope
  have h₁:σ*(B₁+ρmax*L₁*δ)≤ρmax*(18048*K*Real.sqrt eps*(1+transportDerivativeCost)+
      2*σ*L₁^2*Real.exp transportDerivativeCost+σ*L₁*δ):=by nlinarith only [hB₁]
  have h₂:τ*(B₂+ρmax*L₂*δ)≤ρmax*(18048*K*Real.sqrt eps*(1+transportDerivativeCost)+
      2*τ*L₂^2*Real.exp transportDerivativeCost+τ*L₂*δ):=by nlinarith only [hB₂]
  have hs:=mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show 0≤(1+2*transportDerivativeCost)*transportGaussianCost^2 by positivity [transportDerivativeCost_pos])
  rw [hL₁eq,hL₂eq] at hs ⊢
  unfold δ at hs ⊢
  simp_rw [show -K^2/(4*t^2)= -(K^2/4)/t^2 by ring] at hs ⊢
  convert hs using 1 <;> ring

theorem transportGrid_heat_integrated (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a d g K σ τ υ corr:ℝ) (ha:a≠0) (hg:g≠0) (hK:0≤K) (hK2:1≤K^2/4)
    (he:0<eps) (he1:eps≤1) (hσ:0<σ) (hτ:0<τ) (hσυ:σ≤υ) (hτυ:τ≤υ)
    (hR:particleR n b=σ^2) (hS:particleR n c=τ^2) (hT:particleR n e=υ^2)
    (hW₁:W₁=12*K*σ) (hW₂:W₂=12*K*τ) (hW₃:W₃=12*K*υ)
    (haσ:a^2=σ^2) (hdτ:d^2+g^2=τ^2) (hc:a*d=corr*σ*τ) (hρ:|corr|≤1/2)
    (hm₁:K*σ≤m₁) (hm₂:K*τ≤m₂):
    ‖transportGridHeatIntegral w x y z b c e m₁ m₂ a d g 1-
       transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ 0 0 (fun _=>1)‖≤
      2*(1+2*transportDerivativeCost)*transportGaussianCost^2*ρmax*
        (36096*K*Real.sqrt eps*(1+transportDerivativeCost)+8*Real.exp transportDerivativeCost*transportDerivativeCost^2*eps+
          2*transportDerivativeCost*Real.exp (-(K^2/4))):=by
  let F:=transportGridHeatIntegral w x y z b c e m₁ m₂ a d g
  let G:=transportHeatEnvelope ρmax K eps σ τ
  let C:ℝ:=(1+2*transportDerivativeCost)*transportGaussianCost^2*ρmax*
      (36096*K*Real.sqrt eps*(1+transportDerivativeCost)+2*Real.exp transportDerivativeCost*transportDerivativeCost^2*(σ*eps^2+τ*eps^2)+
        2*transportDerivativeCost*(σ*eps+τ*eps))
  have hC:0≤C:=by unfold C; positivity [H.hρ, transportDerivativeCost_pos]
  have hf:Continuous F:=transportGrid_heat_continuous w x y z b c e m₁ m₂ H.window.hm₁ H.window.hm₂ a d g
  have hG:IntervalIntegrable G volume 0 1:=transportHeatEnvelope_integrable ρmax K eps σ τ he hσ hτ
  have hd (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):HasDerivAt F (transportGridHeatError w x y z b c e m₁ m₂ a d g t) t:=
    transportGrid_heat_derivative w x y z b c e m₁ m₂ H.window.hm₁ H.window.hm₂ a d g t ha hg ht.1.ne'
  have hbd (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):‖deriv F t‖≤G t:=by
    rw [(hd t ht).deriv]
    exact transportGrid_heat_envelope w x y z H a d g t K σ τ υ corr ha hg ht.1 hK he he1 hσ hτ hσυ hτυ hR hS hT hW₁ hW₂ hW₃ haσ hdτ hc hρ hm₁ hm₂
  have hgC (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):G t≤(⟨C,hC⟩:NNReal):=
    transportHeatEnvelope_uniform ρmax K eps σ τ t H.hρ he hσ hτ ht.1.le
  have hdist:=transport_integrate_deriv_bound F hf G hG ⟨C,hC⟩ (fun t ht=>(hd t ht).differentiableAt) hbd hgC
  have hzero:F 0=transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ 0 0 (fun _=>1):=
    transportGrid_heat_zero w x y z b c e m₁ m₂ H.window.hm₁ H.window.hm₂ a d g
  rw [hzero] at hdist
  have hGbd:=transportHeatEnvelope_integral ρmax K eps σ τ H.hρ he hσ hτ hK2
  exact hdist.trans ((mul_le_mul_of_nonneg_left hGbd (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
end
end YangEvenCuts
