import YangEvenCuts.TransportCenteredTriangle
import YangEvenCuts.TransportLocalUniform
import YangEvenCuts.TransportRoundedLocal
namespace YangEvenCuts
set_option maxHeartbeats 500000
theorem transport_centered_local_density (r s t:ℕ) (p:ℤ×ℤ)
    (h₁:-(r:ℤ)≤p.1) (h₂:-(s:ℤ)≤p.2) (h₃:p.1+p.2≤(t:ℤ)):
    let H:=transportCentersToNat r s t p
    transportLocalDensity r s t H.1 H.2.1 H.2.2=
      transportCenteredDensity r s t p.1 p.2:=by
  dsimp only
  have hr:(((r:ℤ)+p.1).toNat:ℤ)=(r:ℤ)+p.1:=Int.toNat_of_nonneg (by omega)
  have hs:(((s:ℤ)+p.2).toNat:ℤ)=(s:ℤ)+p.2:=Int.toNat_of_nonneg (by omega)
  have ht:(((t:ℤ)-p.1-p.2).toNat:ℤ)=(t:ℤ)-p.1-p.2:=Int.toNat_of_nonneg (by omega)
  have hr':(((r:ℤ)+p.1).toNat:ℝ)=(r:ℝ)+(p.1:ℝ):=by exact_mod_cast hr
  have hs':(((s:ℤ)+p.2).toNat:ℝ)=(s:ℝ)+(p.2:ℝ):=by exact_mod_cast hs
  have ht':(((t:ℤ)-p.1-p.2).toNat:ℝ)=(t:ℝ)-(p.1:ℝ)-(p.2:ℝ):=by exact_mod_cast ht
  unfold transportCentersToNat transportLocalDensity transportCenteredDensity transportCenteredQuadratic
  dsimp only
  rw [hr',hs',ht']
  push_cast
  congr 2 <;> ring

theorem transport_centered_local_bound (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) (K:ℝ) (hK:1≤K) (p:ℤ×ℤ)
    (hw₁:|(p.1:ℝ)|≤K*Real.sqrt r) (hw₂:|(p.2:ℝ)|≤K*Real.sqrt s)
    (hl₁:|(p.1:ℝ)|≤(r:ℝ)/2) (hl₂:|(p.2:ℝ)|≤(s:ℝ)/2) (hl₃:|(p.1:ℝ)+(p.2:ℝ)|≤(t:ℝ)/2):
    let B:=55*K^3/Real.sqrt r
    |transportMultiCenteredMass r s t p-transportCenteredDensity r s t p.1 p.2|≤
      transportCenteredDensity r s t p.1 p.2*(B*Real.exp B):=by
  dsimp only
  have hs:0<s:=hr.trans_le hrs
  have ht:0<t:=hs.trans_le hst
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hs':0<(s:ℝ):=by exact_mod_cast hs
  have ht':0<(t:ℝ):=by exact_mod_cast ht
  have h₁:-(r:ℤ)≤p.1:=by
    have hh:-(r:ℝ)≤p.1:=by linarith [(abs_le.mp hl₁).1]
    exact_mod_cast hh
  have h₂:-(s:ℤ)≤p.2:=by
    have hh:-(s:ℝ)≤p.2:=by linarith [(abs_le.mp hl₂).1]
    exact_mod_cast hh
  have h₃:p.1+p.2≤(t:ℤ):=by
    have hh:(p.1:ℝ)+(p.2:ℝ)≤t:=by linarith [(abs_le.mp hl₃).2]
    exact_mod_cast hh
  let h:=((r:ℤ)+p.1).toNat
  let i:=((s:ℤ)+p.2).toNat
  let j:=((t:ℤ)-p.1-p.2).toNat
  have hh:(h:ℤ)=(r:ℤ)+p.1:=Int.toNat_of_nonneg (by omega)
  have hi:(i:ℤ)=(s:ℤ)+p.2:=Int.toNat_of_nonneg (by omega)
  have hj:(j:ℤ)=(t:ℤ)-p.1-p.2:=Int.toNat_of_nonneg (by omega)
  have hh':(h:ℝ)=(r:ℝ)+p.1:=by exact_mod_cast hh
  have hi':(i:ℝ)=(s:ℝ)+p.2:=by exact_mod_cast hi
  have hj':(j:ℝ)=(t:ℝ)-p.1-p.2:=by exact_mod_cast hj
  have hn:r+s+t=h+i+j:=by omega
  have hw₃:|(p.1:ℝ)+(p.2:ℝ)|≤2*K*Real.sqrt t:=by
    calc
      _≤|(p.1:ℝ)|+|(p.2:ℝ)|:=abs_add_le _ _
      _≤K*Real.sqrt r+K*Real.sqrt s:=add_le_add hw₁ hw₂
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (r:ℝ)≤t by exact_mod_cast hrs.trans hst)) (show 0≤K by linarith),
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (s:ℝ)≤t by exact_mod_cast hst)) (show 0≤K by linarith)]
  have H:=transport_multinomial_log_uniform r s t h i j hr hrs hst K hK hn
    (by rw [hh',add_sub_cancel_left]; exact hl₁)
    (by rw [hi',add_sub_cancel_left]; exact hl₂)
    (by rw [hj',show (t:ℝ)-(p.1:ℝ)-(p.2:ℝ)-t= -((p.1:ℝ)+(p.2:ℝ)) by ring,abs_neg]; exact hl₃)
    (by rw [hh',add_sub_cancel_left]; nlinarith [show 0≤K*Real.sqrt r by positivity])
    (by rw [hi',add_sub_cancel_left]; nlinarith [show 0≤K*Real.sqrt s by positivity])
    (by rw [hj',show (t:ℝ)-(p.1:ℝ)-(p.2:ℝ)-t= -((p.1:ℝ)+(p.2:ℝ)) by ring,abs_neg]; exact hw₃)
  have hden:transportLocalDensity r s t h i j=transportCenteredDensity r s t p.1 p.2:=
    transport_centered_local_density r s t p h₁ h₂ h₃
  rw [hden] at H
  exact transport_log_relative _ _ _ (transportMultinomialMass_pos r s t h i j hr hs ht)
    (transportCenteredDensity_pos r s t p.1 p.2 hr' hs' ht') (by positivity) H
end YangEvenCuts
