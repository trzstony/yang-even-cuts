import YangEvenCuts.TransportRoundedLocal
import YangEvenCuts.TransportLocalUniform
namespace YangEvenCuts
open MeasureTheory
set_option maxHeartbeats 400000

theorem transport_rounded_local_uniform (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (a b c K:ℝ) (hK:1≤K) (ha:0<a) (hc:0<c)
    (hR:a^2=(r:ℝ)*(s+t:ℕ)/(r+s+t:ℕ)) (hS:b^2+c^2=(s:ℝ)*(r+t:ℕ)/(r+s+t:ℕ))
    (hC:a*b= -(r:ℝ)*s/(r+s+t:ℕ)) (m n l j:ℤ)
    (hl:-m<l) (hl':l<m) (hj:-n<j) (hj':j<n)
    (hw₁:|(l:ℝ)|≤K*Real.sqrt r) (hw₂:|(j:ℝ)|≤K*Real.sqrt s):
    let B:=55*K^3/Real.sqrt r
    |transportRoundedMass (transportGaussianMeasure a b c) m n l j-transportCenteredDensity r s t l j|≤
      transportCenteredDensity r s t l j*(B*Real.exp B):=by
  dsimp only
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hs':0<(s:ℝ):=by exact_mod_cast hr.trans_le hrs
  have ht':0<(t:ℝ):=by exact_mod_cast (hr.trans_le hrs).trans_le hst
  have hrs':(r:ℝ)≤s:=by exact_mod_cast hrs
  have hst':(s:ℝ)≤t:=by exact_mod_cast hst
  have hrt':(r:ℝ)≤t:=hrs'.trans hst'
  have hK0:0≤K:=by linarith
  let B:=((2*|(l:ℝ)|+1)/r+(2*|(j:ℝ)|+1)/s+2*(2*|(l:ℝ)+(j:ℝ)|+2)/t)/2
  have hB:0≤B:=by unfold B; positivity
  have hw₃:|(l:ℝ)+(j:ℝ)|≤2*K*Real.sqrt t:=by
    calc
      _≤|(l:ℝ)|+|(j:ℝ)|:=abs_add_le _ _
      _≤K*Real.sqrt r+K*Real.sqrt s:=add_le_add hw₁ hw₂
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrt') hK0,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst') hK0]
  have hL₁:|(l:ℝ)| /r≤2*K/Real.sqrt r:=(transport_local_slot_scale r r K l hr' le_rfl hK0 (by nlinarith [show 0≤K*Real.sqrt r by positivity])).1
  have hL₂:|(j:ℝ)| /s≤2*K/Real.sqrt r:=(transport_local_slot_scale s r K j hr' hrs' hK0 (by nlinarith [show 0≤K*Real.sqrt s by positivity])).1
  have hL₃:|(l:ℝ)+(j:ℝ)| /t≤2*K/Real.sqrt r:=(transport_local_slot_scale t r K _ hr' hrt' hK0 hw₃).1
  have hr1:1≤(r:ℝ):=by exact_mod_cast hr
  have hrSq:(r:ℝ)≤(r:ℝ)^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hr'.le]
  have hInv:1/(r:ℝ)≤1/Real.sqrt r:=one_div_le_one_div_of_le (Real.sqrt_pos.2 hr') ((Real.sqrt_le_left hr'.le).2 hrSq)
  have hIs:1/(s:ℝ)≤1/(r:ℝ):=one_div_le_one_div_of_le hr' hrs'
  have hIt:1/(t:ℝ)≤1/(r:ℝ):=one_div_le_one_div_of_le hr' hrt'
  have hK3:K≤K^3:=by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0≤K*(K+1) by positivity)]
  have hK3':1≤K^3:=hK.trans hK3
  have hA:1/Real.sqrt r≤K^3/Real.sqrt r:=div_le_div_of_nonneg_right hK3' (Real.sqrt_nonneg _)
  have hB':K/Real.sqrt r≤K^3/Real.sqrt r:=div_le_div_of_nonneg_right hK3 (Real.sqrt_nonneg _)
  have hb:B≤55*K^3/Real.sqrt r:=by
    have he:B=|(l:ℝ)| /r+|(j:ℝ)| /s+2*(|(l:ℝ)+(j:ℝ)| /t)+
        (1/(r:ℝ)+1/(s:ℝ)+4/(t:ℝ))/2:=by unfold B; ring
    rw [he]
    rw [show 4/(t:ℝ)=4*(1/(t:ℝ)) by ring]
    simp only [mul_div_assoc] at hL₁ hL₂ hL₃ ⊢
    linarith only [hL₁,hL₂,hL₃,hInv,hIs,hIt,hA,hB',show 0≤K^3/Real.sqrt r by positivity]
  have hden:=transportRoundedMass_interior r s t a b c hr' hs' ht' ha hc (by simpa only [Nat.cast_add] using hR)
    (by simpa only [Nat.cast_add] using hS) (by simpa only [Nat.cast_add] using hC) m n l j hl hl' hj hj'
  rw [hden]
  have h:=transport_rounded_hat_local r s t hr' hs' ht' l j
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul hb (Real.exp_le_exp.mpr hb) (Real.exp_nonneg _) (hB.trans hb))
    (transportCenteredDensity_nonneg r s t l j hr'.le hs'.le ht'.le))
end YangEvenCuts
