import YangEvenCuts.TransportNeighbor
import YangEvenCuts.TransportWindowCutoff
namespace YangEvenCuts
set_option maxHeartbeats 450000

theorem transport_neighborhood_degrees (r s t:ℕ) (K:ℝ) (p:ℤ×ℤ)
    (hp:p∈transportNeighbors r s t K):
    let n:=r+s+t
    let d:=transportCentersToNat r s t p
    d.1+d.2.1+d.2.2=n ∧
    |(d.1:ℝ)-r|≤10*K*Real.sqrt (particleR n r) ∧
    |(d.2.1:ℝ)-s|≤10*K*Real.sqrt (particleR n s) ∧
    |(d.2.2:ℝ)-t|≤10*K*Real.sqrt (particleR n t):=by
  classical
  obtain ⟨hp,hwin⟩:=Finset.mem_filter.mp hp
  unfold transportCenteredTriangle at hp
  obtain ⟨q,hq,hqp⟩:=Finset.mem_map.mp hp
  subst p
  rw [transportCentersToNat_map r s t q hq]
  dsimp only
  let n:=r+s+t
  have hsum:q.1+q.2≤n:=(transportMultiTriangle_mem _ _).1 hq
  have h₃:( (n-q.1-q.2:ℕ):ℝ)= (n:ℝ)-q.1-q.2:=by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  unfold transportAllowed at hwin
  change |(((q.1:ℤ)-r:ℤ):ℝ)|≤_ ∧ |(((q.2:ℤ)-s:ℤ):ℝ)|≤_ ∧
    |(((q.1:ℤ)-r:ℤ):ℝ)+(((q.2:ℤ)-s:ℤ):ℝ)|≤_ at hwin
  push_cast at hwin
  refine ⟨by omega,hwin.1,hwin.2.1,?_⟩
  rw [h₃,show (n:ℝ)-q.1-q.2-t= -(((q.1:ℝ)-r)+((q.2:ℝ)-s)) by unfold n; push_cast; ring,abs_neg]
  exact hwin.2.2

theorem transport_drift_eventual (δ:ℝ) (hδ:0<δ):
    ∃ N:ℕ,1≤N ∧ ∀ r n b:ℕ,N≤r → r≤b → b<n →
      10*transportK r*Real.sqrt (particleR n b)≤δ*(b:ℝ):=by
  obtain ⟨N,hN⟩:=pairMode_pow_cutoff (3/8) (400/δ) (by norm_num) (by positivity)
  refine ⟨N+1,by omega,?_⟩
  intro r n b hr hrb hbn
  have hr0:0<r:=by omega
  have hrR:0<(r:ℝ):=by exact_mod_cast hr0
  have hb:0<b:=by omega
  have hR:=transport_particleR_min hb hbn
  have hK:0≤transportK r:=by unfold transportK; positivity
  have hpow:=hN r (by omega)
  have h400:400≤δ*(r:ℝ)^(3/8:ℝ):=by
    have hh:400≤(r:ℝ)^(3/8:ℝ)*δ:=(div_le_iff₀ hδ).mp hpow
    linarith only [hh]
  have hKsmall:10*transportK r≤δ*Real.sqrt r:=by
    calc
      _≤400*(r:ℝ)^(1/8:ℝ):=by linarith [transport_K_upper (r:=r) (by omega)]
      _≤(δ*(r:ℝ)^(3/8:ℝ))*(r:ℝ)^(1/8:ℝ):=mul_le_mul_of_nonneg_right h400 (by positivity)
      _=δ*Real.sqrt r:=by rw [mul_assoc,←Real.rpow_add hrR,Real.sqrt_eq_rpow]; norm_num
  calc
    _≤10*transportK r*Real.sqrt b:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR.2.1) (by positivity)
    _≤δ*Real.sqrt r*Real.sqrt b:=mul_le_mul_of_nonneg_right hKsmall (Real.sqrt_nonneg _)
    _≤δ*Real.sqrt b*Real.sqrt b:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hrb)) hδ.le) (Real.sqrt_nonneg _)
    _=δ*(b:ℝ):=by rw [mul_assoc,Real.mul_self_sqrt (by positivity)]

theorem transport_neighbor_drift_bound (δ:ℝ) (hδ:0<δ):
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ), N ≤ r → r ≤ s → s ≤ t → ∀ (p:ℤ×ℤ), p∈transportNeighbors r s t (transportK r) →
      let d:=transportCentersToNat r s t p
      d.1+d.2.1+d.2.2=r+s+t ∧
      |(d.1:ℝ)-r|≤δ*r ∧ |(d.2.1:ℝ)-s|≤δ*s ∧ |(d.2.2:ℝ)-t|≤δ*t:=by
  obtain ⟨N,hN,h⟩:=transport_drift_eventual δ hδ
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst p hp
  obtain ⟨hn,h₁,h₂,h₃⟩:=transport_neighborhood_degrees r s t (transportK r) p hp
  exact ⟨hn,h₁.trans (h r (r+s+t) r hr le_rfl (by omega)),h₂.trans (h r (r+s+t) s hr hrs (by omega)),
    h₃.trans (h r (r+s+t) t hr (hrs.trans hst) (by omega))⟩
end YangEvenCuts
