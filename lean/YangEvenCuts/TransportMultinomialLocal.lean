import YangEvenCuts.TransportMultinomialLog
namespace YangEvenCuts
set_option maxHeartbeats 650000
noncomputable def transportLocalDensity (r s t h i j:ℕ):ℝ:=
  let n:=r+s+t
  let l₁:ℝ:=(h:ℝ)-r
  let l₂:ℝ:=(i:ℝ)-s
  let l₃:ℝ:=(j:ℝ)-t
  Real.exp (-(l₁^2/r+l₂^2/s+l₃^2/t)/2)/(2*Real.pi*Real.sqrt ((r:ℝ)*s*t/n))

theorem transportLocalDensity_pos (r s t h i j:ℕ) (hr:0 < r) (hs:0 < s) (ht:0 < t):
    0 < transportLocalDensity r s t h i j:=by unfold transportLocalDensity; dsimp only; positivity

theorem transport_multinomial_log_local (r s t h i j:ℕ)
    (hr:0 < r) (hs:0 < s) (ht:0 < t) (hh:0 < h) (hi:0 < i) (hj:0 < j)
    (hn:r+s+t=h+i+j)
    (hl₁:|(h:ℝ)-r|≤(r:ℝ)/2) (hl₂:|(i:ℝ)-s|≤(s:ℝ)/2) (hl₃:|(j:ℝ)-t|≤(t:ℝ)/2):
    let n:=r+s+t
    let l₁:ℝ:=(h:ℝ)-r
    let l₂:ℝ:=(i:ℝ)-s
    let l₃:ℝ:=(j:ℝ)-t
    |Real.log (transportMultinomialMass r s t h i j)-Real.log (transportLocalDensity r s t h i j)|≤
      1/(12*(n:ℝ))+1/(12*(h:ℝ))+1/(12*(i:ℝ))+1/(12*(j:ℝ))+
        (|l₁|/r+|l₂|/s+|l₃|/t)+2*(|l₁|^3/(r:ℝ)^2+|l₂|^3/(s:ℝ)^2+|l₃|^3/(t:ℝ)^2):=by
  dsimp only
  let n:=r+s+t
  let l₁:ℝ:=(h:ℝ)-r
  let l₂:ℝ:=(i:ℝ)-s
  let l₃:ℝ:=(j:ℝ)-t
  have hn0:0<n:=by omega
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hs':0<(s:ℝ):=by exact_mod_cast hs
  have ht':0<(t:ℝ):=by exact_mod_cast ht
  have hsum:l₁+l₂+l₃=0:=by
    have h':(r:ℝ)+s+t=h+i+j:=by exact_mod_cast hn
    unfold l₁ l₂ l₃
    linarith
  have hH:(r:ℝ)+l₁=h:=by unfold l₁; ring
  have hI:(s:ℝ)+l₂=i:=by unfold l₂; ring
  have hJ:(t:ℝ)+l₃=j:=by unfold l₃; ring
  have hE₁:=transport_slot_entropy (r:ℝ) l₁ hr' hl₁
  have hE₂:=transport_slot_entropy (s:ℝ) l₂ hs' hl₂
  have hE₃:=transport_slot_entropy (t:ℝ) l₃ ht' hl₃
  rw [hH] at hE₁
  rw [hI] at hE₂
  rw [hJ] at hE₃
  have hL₁:=transport_slot_log (r:ℝ) l₁ hr' hl₁
  have hL₂:=transport_slot_log (s:ℝ) l₂ hs' hl₂
  have hL₃:=transport_slot_log (t:ℝ) l₃ ht' hl₃
  rw [hH] at hL₁
  rw [hI] at hL₂
  rw [hJ] at hL₃
  have hlog:=transportMultinomialMass_log r s t h i j hr hs ht hh hi hj hn
  dsimp only at hlog
  have hD:Real.log (transportLocalDensity r s t h i j)=
      -(l₁^2/r+l₂^2/s+l₃^2/t)/2-Real.log (2*Real.pi*Real.sqrt ((r:ℝ)*s*t/n)):=by
    unfold transportLocalDensity
    dsimp only
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp]
  rw [hlog,hD]
  have heq:transportStirlingRemainder (r+s+t)-transportStirlingRemainder h-transportStirlingRemainder i-transportStirlingRemainder j-
       Real.log (2*Real.pi*Real.sqrt ((r:ℝ)*s*t/(r+s+t:ℕ)))-
      (1/2:ℝ)*(Real.log ((h:ℝ)/r)+Real.log ((i:ℝ)/s)+Real.log ((j:ℝ)/t))-
      ((h:ℝ)*Real.log ((h:ℝ)/r)+(i:ℝ)*Real.log ((i:ℝ)/s)+(j:ℝ)*Real.log ((j:ℝ)/t))-
      (-(l₁^2/r+l₂^2/s+l₃^2/t)/2-Real.log (2*Real.pi*Real.sqrt ((r:ℝ)*s*t/n)))=
    transportStirlingRemainder n-transportStirlingRemainder h-transportStirlingRemainder i-transportStirlingRemainder j-
      (1/2:ℝ)*(Real.log ((h:ℝ)/r)+Real.log ((i:ℝ)/s)+Real.log ((j:ℝ)/t))-
      (((h:ℝ)*Real.log ((h:ℝ)/r)-l₁-l₁^2/(2*r))+
       ((i:ℝ)*Real.log ((i:ℝ)/s)-l₂-l₂^2/(2*s))+
       ((j:ℝ)*Real.log ((j:ℝ)/t)-l₃-l₃^2/(2*t))) :=by
    change _=_
    simp only [n]
    have hh: l₃=-l₁-l₂:=by linarith
    rw [hh]
    ring
  rw [heq]
  obtain ⟨hN₀,hN₁⟩:=transportStirlingRemainder_bounds n hn0
  obtain ⟨hH₀,hH₁⟩:=transportStirlingRemainder_bounds h hh
  obtain ⟨hI₀,hI₁⟩:=transportStirlingRemainder_bounds i hi
  obtain ⟨hJ₀,hJ₁⟩:=transportStirlingRemainder_bounds j hj
  rw [abs_le] at hE₁ hE₂ hE₃ hL₁ hL₂ hL₃ ⊢
  simp only [mul_div_assoc,n,l₁,l₂,l₃] at hN₀ hN₁ hH₀ hH₁ hI₀ hI₁ hJ₀ hJ₁ hE₁ hE₂ hE₃ hL₁ hL₂ hL₃ ⊢
  constructor <;> linarith only [hN₀,hN₁,hH₀,hH₁,hI₀,hI₁,hJ₀,hJ₁,hE₁.1,hE₁.2,hE₂.1,hE₂.2,hE₃.1,hE₃.2,hL₁.1,hL₁.2,hL₂.1,hL₂.2,hL₃.1,hL₃.2]
end YangEvenCuts
