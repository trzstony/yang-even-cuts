import YangEvenCuts.TransportRelativeError
namespace YangEvenCuts
set_option maxHeartbeats 500000

theorem transport_local_slot_scale (R r K l:ℝ) (hr:0<r) (hR:r≤R) (hK:0≤K)
    (hl:|l|≤2*K*Real.sqrt R):
    |l| /R≤2*K/Real.sqrt r ∧ |l|^3/R^2≤8*K^3/Real.sqrt r:=by
  have hR':0<R:=hr.trans_le hR
  have hs:0<Real.sqrt R:=Real.sqrt_pos.2 hR'
  have hs':0<Real.sqrt r:=Real.sqrt_pos.2 hr
  have hsq:=Real.sq_sqrt hR'.le
  have hroot:Real.sqrt r≤Real.sqrt R:=Real.sqrt_le_sqrt hR
  constructor
  · calc
      _≤2*K*Real.sqrt R/R:=div_le_div_of_nonneg_right hl hR'.le
      _=2*K/Real.sqrt R:=by rw [←hsq,Real.sqrt_sq hs.le]; field_simp
      _≤_:=div_le_div_of_nonneg_left (by positivity) hs' hroot
  · have hp:=pow_le_pow_left₀ (abs_nonneg l) hl 3
    calc
      _≤(2*K*Real.sqrt R)^3/R^2:=div_le_div_of_nonneg_right hp (sq_nonneg _)
      _=8*K^3/Real.sqrt R:=by rw [←hsq,Real.sqrt_sq hs.le]; field_simp <;> ring
      _≤_:=div_le_div_of_nonneg_left (by positivity) hs' hroot

theorem transport_multinomial_log_uniform (r s t h i j:ℕ)
    (hr:0<r) (hrs:r≤s) (hst:s≤t) (K:ℝ) (hK:1≤K)
    (hn:r+s+t=h+i+j)
    (hl₁:|(h:ℝ)-r|≤(r:ℝ)/2) (hl₂:|(i:ℝ)-s|≤(s:ℝ)/2) (hl₃:|(j:ℝ)-t|≤(t:ℝ)/2)
    (hw₁:|(h:ℝ)-r|≤2*K*Real.sqrt r) (hw₂:|(i:ℝ)-s|≤2*K*Real.sqrt s)
    (hw₃:|(j:ℝ)-t|≤2*K*Real.sqrt t):
    |Real.log (transportMultinomialMass r s t h i j)-Real.log (transportLocalDensity r s t h i j)|≤
      55*K^3/Real.sqrt r:=by
  have hs:0<s:=hr.trans_le hrs
  have ht:0<t:=hs.trans_le hst
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hs':0<(s:ℝ):=by exact_mod_cast hs
  have ht':0<(t:ℝ):=by exact_mod_cast ht
  have hrs':(r:ℝ)≤s:=by exact_mod_cast hrs
  have hrt':(r:ℝ)≤t:=by exact_mod_cast hrs.trans hst
  have hh':(r:ℝ)/2≤ h:=by linarith [(abs_le.mp hl₁).1]
  have hi':(s:ℝ)/2≤ i:=by linarith [(abs_le.mp hl₂).1]
  have hj':(t:ℝ)/2≤ j:=by linarith [(abs_le.mp hl₃).1]
  have hh:0<h:=by exact_mod_cast (show 0<(h:ℝ) by linarith)
  have hi:0 < i:=by exact_mod_cast (show 0<(i:ℝ) by linarith)
  have hj:0<j:=by exact_mod_cast (show 0<(j:ℝ) by linarith)
  have hN:(r:ℝ)≤(r+s+t:ℕ):=by exact_mod_cast (show r≤r+s+t by omega)
  have hN₀:1/(12*((r+s+t:ℕ):ℝ))≤1/(12*(r:ℝ)):=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hN (by norm_num))
  have hH:1/(12*(h:ℝ))≤1/(6*(r:ℝ)):=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hI:1/(12*(i:ℝ))≤1/(6*(r:ℝ)):=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hJ:1/(12*(j:ℝ))≤1/(6*(r:ℝ)):=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨hL₁,hQ₁⟩:=transport_local_slot_scale (r:ℝ) (r:ℝ) K ((h:ℝ)-r) hr' le_rfl (by linarith) hw₁
  obtain ⟨hL₂,hQ₂⟩:=transport_local_slot_scale (s:ℝ) (r:ℝ) K ((i:ℝ)-s) hr' hrs' (by linarith) hw₂
  obtain ⟨hL₃,hQ₃⟩:=transport_local_slot_scale (t:ℝ) (r:ℝ) K ((j:ℝ)-t) hr' hrt' (by linarith) hw₃
  have hR1:1≤(r:ℝ):=by exact_mod_cast hr
  have hRroot:Real.sqrt r≤(r:ℝ):=by
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hInv:1/(r:ℝ)≤1/Real.sqrt r:=one_div_le_one_div_of_le (Real.sqrt_pos.2 hr') hRroot
  have hK3:K≤K^3:=by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0≤K*(K+1) by positivity)]
  have hK3':1≤K^3:=hK.trans hK3
  have hA:1/Real.sqrt r≤K^3/Real.sqrt r:=div_le_div_of_nonneg_right hK3' (Real.sqrt_nonneg _)
  have hB:K/Real.sqrt r≤K^3/Real.sqrt r:=div_le_div_of_nonneg_right hK3 (Real.sqrt_nonneg _)
  have H:=transport_multinomial_log_local r s t h i j hr hs ht hh hi hj hn hl₁ hl₂ hl₃
  dsimp only at H
  apply H.trans
  have hhN:1/(12*(r:ℝ))+3*(1/(6*(r:ℝ)))≤1/(r:ℝ):=by
    field_simp
    <;> norm_num
  simp only [mul_div_assoc] at hL₁ hL₂ hL₃ hQ₁ hQ₂ hQ₃ ⊢
  linarith only [hN₀,hH,hI,hJ,hL₁,hL₂,hL₃,hQ₁,hQ₂,hQ₃,hhN,hInv,hA,hB]
end YangEvenCuts
