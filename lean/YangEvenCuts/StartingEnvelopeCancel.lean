import YangEvenCuts.StartingScalarCancellation
import YangEvenCuts.StartingStateNormalized

namespace YangEvenCuts

theorem startingEnvelope_cancel (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (u:ℝ) (hu:0≤u) (hu1:u<1) :
    let n:=r+s+t
    let a:=slotFraction n r
    let b:=slotFraction n s
    let c:=slotFraction n t
    let U:=startTriU a b c u
    let V:=startTriV a b c u
    let u₁:=startingAngleParameter a c u
    let u₂:=startingAngleParameter b c u
    let C:= (startingAngleH u₁)^(2*n-2*r)*(weightedA U V)^(4*r)*
      ((startingAngleH u₂)^(2*n-2*s)*(weightedB U V)^(4*s))
    C*weightedEnvelope r s t=(dilationG U)^(2*n)*(startingAngleH u)^(2*t) := by
  let n:=r+s+t
  let a:=slotFraction n r
  let b:=slotFraction n s
  let c:=slotFraction n t
  let U:=startTriU a b c u
  let V:=startTriV a b c u
  let U₀:=fractionU a b c
  let V₀:=fractionU₂ a b c
  let u₁:=startingAngleParameter a c u
  let u₂:=startingAngleParameter b c u
  let H:=startingAngleH u
  let H₁:=startingAngleH u₁
  let H₂:=startingAngleH u₂
  have hn:0<n:=by unfold n; omega
  have ha:=slotFraction_pos n r hr hn
  have hb:=slotFraction_pos n s hs hn
  have hc:=slotFraction_pos n t ht hn
  have habc:a+b+c=1:=slotFraction_sum r s t hn
  have h:=startTri_parameters a b c u ha hb hc habc hu hu1
  change 0<U ∧ 0<V ∧ U*V<1 ∧ weightedA U V^2=weightedA U₀ V₀^2*(H₁/H) ∧
    weightedB U V^2=weightedB U₀ V₀^2*(H₂/H) ∧ dilationG U=dilationG U₀*H₁*H₂/H ∧ _ at h
  have h₁:=startingAngleParameter_lt_one a b c u ha hb hc habc hu hu1
  have h₂:=startingAngleParameter_lt_one b a c u hb ha hc (by linarith) hu hu1
  have hH:0<H:=startingAngleH_pos u hu hu1
  have he:=fractionConstant_eq_envelope r s t hr hs ht
  change dilationG U₀^(2*n)=weightedA U₀ V₀^(4*r)*weightedB U₀ V₀^(4*s)*weightedEnvelope r s t at he
  change H₁^(2*n-2*r)*weightedA U V^(4*r)*(H₂^(2*n-2*s)*weightedB U V^(4*s))*weightedEnvelope r s t=_
  change _=dilationG U^(2*n)*H^(2*t)
  have hA:weightedA U V^(4*r)=weightedA U₀ V₀^(4*r)*(H₁/H)^(2*r):=by
    rw [show 4*r=2*(2*r) by omega,pow_mul,h.2.2.2.1,mul_pow,← pow_mul]
  have hB:weightedB U V^(4*s)=weightedB U₀ V₀^(4*s)*(H₂/H)^(2*s):=by
    rw [show 4*s=2*(2*s) by omega,pow_mul,h.2.2.2.2.1,mul_pow,← pow_mul]
  rw [hA,hB,h.2.2.2.2.2.1]
  calc
    _ = (weightedA U₀ V₀^(4*r)*weightedB U₀ V₀^(4*s)*weightedEnvelope r s t)*
      (H₁^(2*n-2*r)*H₁^(2*r))*(H₂^(2*n-2*s)*H₂^(2*s))/(H^(2*r)*H^(2*s)) := by
        rw [div_pow,div_pow]
        ring
    _ = dilationG U₀^(2*n)*H₁^(2*n)*H₂^(2*n)/(H^(2*r)*H^(2*s)) := by
      rw [← he,← pow_add,← pow_add]
      rw [show 2*n-2*r+2*r=2*n by unfold n; omega,show 2*n-2*s+2*s=2*n by unfold n; omega]
    _ = _ := by
      rw [div_pow,mul_pow,mul_pow,← pow_add,show 2*n=2*r+2*s+2*t by unfold n; omega,pow_add]
      field_simp [hH.ne']
      rw [pow_add H]
      ring

end YangEvenCuts
