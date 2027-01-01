import YangEvenCuts.TransportGridErrorAll
import YangEvenCuts.TransportIntegrals
namespace YangEvenCuts
set_option maxHeartbeats 500000

theorem transportMinL_le (eps a:ℝ) (he:0<eps) (he1:eps≤1) (ha:0<a):
    transportMinL eps a≤transportDerivativeCost:=by
  unfold transportMinL
  calc
    _≤transportDerivativeCost*eps:=mul_le_mul_of_nonneg_left (min_le_left _ _) transportDerivativeCost_pos.le
    _≤transportDerivativeCost*1:=mul_le_mul_of_nonneg_left he1 transportDerivativeCost_pos.le
    _=_:=by ring

theorem transportMinL_scale (eps t σ:ℝ) (he:0<eps) (ht:0<t) (hσ:0<σ):
    t*σ*transportMinL eps (t*σ)≤transportDerivativeCost:=by
  unfold transportMinL
  calc
    _≤t*σ*(transportDerivativeCost*(t*σ)⁻¹):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) transportDerivativeCost_pos.le) (by positivity)
    _=transportDerivativeCost:=by field_simp

theorem transport_derivative_combine (σ τ t C L₁ L₂ A₁ A₂ D:ℝ)
    (hσ:0<σ) (hτ:0<τ) (ht:0<t) (hC:|C|≤σ*τ)
    (hL₁:0≤L₁) (hL₂:0≤L₂) (hA₁:0≤A₁) (hA₂:0≤A₂)
    (h₁:t*σ*L₁≤D) (h₂:t*τ*L₂≤D):
    σ*A₁+τ*A₂+t*(σ^2*(L₁*A₁)+|C| *(L₁*A₂)+|C| *(L₂*A₁)+τ^2*(L₂*A₂))≤
      (1+2*D)*(σ*A₁+τ*A₂):=by
  have h₁':t*σ^2*(L₁*A₁)≤D*(σ*A₁):=by
    have hh:=mul_le_mul_of_nonneg_right h₁ (mul_nonneg hσ.le hA₁)
    nlinarith only [hh]
  have h₂':t*τ^2*(L₂*A₂)≤D*(τ*A₂):=by
    have hh:=mul_le_mul_of_nonneg_right h₂ (mul_nonneg hτ.le hA₂)
    nlinarith only [hh]
  have h₃':t*|C| *(L₁*A₂)≤D*(τ*A₂):=by
    have hh:=mul_le_mul_of_nonneg_right hC (show 0≤t*L₁*A₂ by positivity)
    have hhh:=mul_le_mul_of_nonneg_right h₁ (mul_nonneg hτ.le hA₂)
    nlinarith only [hh,hhh]
  have h₄':t*|C| *(L₂*A₁)≤D*(σ*A₁):=by
    have hh:=mul_le_mul_of_nonneg_right hC (show 0≤t*L₂*A₁ by positivity)
    have hhh:=mul_le_mul_of_nonneg_right h₂ (mul_nonneg hσ.le hA₁)
    nlinarith only [hh,hhh]
  nlinarith only [h₁',h₂',h₃',h₄']

theorem transport_baseErr_scaled (ρ K eps σ υ L:ℝ) (hρ:0≤ρ) (hK:0≤K)
    (he:0<eps) (hσ:0<σ) (hυ:σ≤υ) (hL:0≤L) (hD:L≤transportDerivativeCost):
    σ*transportBaseErr ρ (12*K*σ) (12*K*υ) (σ^2) (υ^2) eps L≤
      ρ*(18048*K*Real.sqrt eps*(1+transportDerivativeCost)+
      2*σ*L^2*Real.exp transportDerivativeCost):=by
  have hv:0<υ:=hσ.trans_le hυ
  have hq:σ/υ≤1:=(div_le_one hv).2 hυ
  have ha:σ*(752*(12*K*σ)*Real.sqrt eps/(σ^2)+752*(12*K*υ)*Real.sqrt eps/(υ^2))≤18048*K*Real.sqrt eps:=by
    have hEq:σ*(752*(12*K*σ)*Real.sqrt eps/(σ^2)+752*(12*K*υ)*Real.sqrt eps/(υ^2))=
        9024*K*Real.sqrt eps*(1+σ/υ):=by field_simp; ring
    rw [hEq]
    calc
      _≤9024*K*Real.sqrt eps*(1+1):=mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) (by positivity)
      _=_:=by ring
  have hb:=mul_le_mul ha (show 1+L≤1+transportDerivativeCost by linarith) (by positivity) (by positivity)
  have hc:=mul_le_mul_of_nonneg_left hb hρ
  unfold transportBaseErr
  nlinarith only [hc]
end YangEvenCuts
