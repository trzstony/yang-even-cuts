import YangEvenCuts.StartingEnvelopeCancel
import YangEvenCuts.StartingScale

namespace YangEvenCuts
open scoped BigOperators

theorem startingEnvelope_bound {r s t:ℕ} (hr:0<r) (hs:0<s) (ht:0<t)
    (u:ℝ) (hu:0≤u) (hu1:u<1)
    (f:Form (2*(r+s+t)) (2*r)) (g:Form (2*(r+s+t)) (2*s)) :
    let n:=r+s+t
    let a:=slotFraction n r
    let b:=slotFraction n s
    let c:=slotFraction n t
    ‖physicalStartingState (startingRatio u) (wedge f g)‖^2≤
      weightedEnvelope r s t^2*
      ‖physicalStartingState (startingRatio (startingAngleParameter a c u)) f‖^2*
      ‖physicalStartingState (startingRatio (startingAngleParameter b c u)) g‖^2 := by
  let n:=r+s+t
  let a:=slotFraction n r
  let b:=slotFraction n s
  let c:=slotFraction n t
  let U:=startTriU a b c u
  let V:=startTriV a b c u
  let A:=weightedA U V
  let B:=weightedB U V
  let u₁:=startingAngleParameter a c u
  let u₂:=startingAngleParameter b c u
  let w₁:=startingRatio u₁
  let w₂:=startingRatio u₂
  let H:=startingAngleH u
  let H₁:=startingAngleH u₁
  let H₂:=startingAngleH u₂
  let C:=H₁^(2*n-2*r)*A^(4*r)*(H₂^(2*n-2*s)*B^(4*s))
  let W:=weightedEnvelope r s t
  have hn:0<n:=by unfold n; omega
  have ha:=slotFraction_pos n r hr hn
  have hb:=slotFraction_pos n s hs hn
  have hc:=slotFraction_pos n t ht hn
  have habc:a+b+c=1:=slotFraction_sum r s t hn
  have h:=startTri_parameters a b c u ha hb hc habc hu hu1
  have hU:0<U:=h.1
  have hV:0<V:=h.2.1
  have hA:0<A:=Real.sqrt_pos.mpr (div_pos (dilationG_pos _) (dilationH_pos _))
  have hB:0<B:=Real.sqrt_pos.mpr (div_pos (add_pos hU hV) (dilationH_pos _))
  have h₁:=startingAngleParameter_lt_one a b c u ha hb hc habc hu hu1
  have h₂:=startingAngleParameter_lt_one b a c u hb ha hc (by linarith) hu hu1
  have hH:0<H:=startingAngleH_pos u hu hu1
  have hH₁:0<H₁:=startingAngleH_pos _ h₁.1 h₁.2
  have hH₂:0<H₂:=startingAngleH_pos _ h₂.1 h₂.2
  have hbal:w₁*A*A+w₂*B*B=startingRatio u:=by
    have hh:=h.2.2.2.2.2.2
    change w₁*A^2+w₂*B^2=startingRatio u at hh
    linear_combination hh
  have hh:=startingState_normalized_bound U V w₁ w₂ hU hV f g (even_two_mul r) (even_two_mul s)
  have hC:‖(((dilationG w₁)⁻¹:ℝ):ℂ)^(2*n-2*r)*(A:ℂ)^(2*(2*r))*
      ((((dilationG w₂)⁻¹:ℝ):ℂ)^(2*n-2*s)*(B:ℂ)^(2*(2*s)))‖=C := by
    rw [dilationG_startingRatio u₁ h₁.1 h₁.2,dilationG_startingRatio u₂ h₂.1 h₂.2]
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos hH₁,abs_of_pos hH₂,abs_of_pos hA,abs_of_pos hB,
      show 2*(2*r)=4*r by omega,show 2*(2*s)=4*s by omega]
  change ‖(((dilationG w₁)⁻¹:ℝ):ℂ)^(2*n-2*r)*(A:ℂ)^(2*(2*r))*
      ((((dilationG w₂)⁻¹:ℝ):ℂ)^(2*n-2*s)*(B:ℂ)^(2*(2*s)))‖^2*
    ‖physicalStartingState (w₁*A*A+w₂*B*B) (wedge f g)‖^2≤_ at hh
  rw [hC,hbal] at hh
  change C^2*‖physicalStartingState (startingRatio u) (wedge f g)‖^2≤
    ‖(((dilationG (startingRatio u))⁻¹:ℝ):ℂ)‖^(2*(2*n-(2*r+2*s)))*
      (dilationG U^(2*n+2*n)*‖physicalStartingState w₁ f‖^2*‖physicalStartingState w₂ g‖^2) at hh
  rw [dilationG_startingRatio u hu hu1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH,
    show 2*n-(2*r+2*s)=2*t by unfold n; omega] at hh
  have he:C*W=dilationG U^(2*n)*H^(2*t):=startingEnvelope_cancel r s t hr hs ht u hu hu1
  have he2:(C*W)^2=(dilationG U^(2*n)*H^(2*t))^2:=congrArg (fun x:ℝ=>x^2) he
  have hp:0<C:=by dsimp [C]; positivity
  have hW:0<W:=weightedEnvelope_pos _ _ _
  change ‖physicalStartingState (startingRatio u) (wedge f g)‖^2≤
    W^2*‖physicalStartingState w₁ f‖^2*‖physicalStartingState w₂ g‖^2
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
  calc
    _ ≤ H^(2*(2*t))*(dilationG U^(2*n+2*n)*‖physicalStartingState w₁ f‖^2*‖physicalStartingState w₂ g‖^2) := hh
    _ = _ := by
      rw [show 2*(2*t)=(2*t)*2 by omega,pow_mul,pow_add]
      calc
        _ = (dilationG U^(2*n)*H^(2*t))^2*(‖physicalStartingState w₁ f‖^2*‖physicalStartingState w₂ g‖^2) := by ring
        _ = _ := by rw [← he2]; ring

end YangEvenCuts
