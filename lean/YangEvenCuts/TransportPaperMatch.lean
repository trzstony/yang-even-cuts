import YangEvenCuts.TransportLatticeMatch
import YangEvenCuts.TransportLatticeRate
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 650000

theorem transport_particleR_first_two (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t):
    (r:ℝ)/2≤particleR (r+s+t) r ∧ (s:ℝ)/2≤particleR (r+s+t) s:=by
  have h:=particleR_order hrs hst hr
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hs':0<(s:ℝ):=by exact_mod_cast hr.trans_le hrs
  have hst':(s:ℝ)≤t:=by exact_mod_cast hst
  refine ⟨by linarith only [h.1,hr'],?_⟩
  rw [(transport_particleR_formula r s t hr).2.1]
  push_cast
  apply (le_div_iff₀ (by positivity:0<(r:ℝ)+s+t)).2
  nlinarith only [mul_nonneg hs'.le (show 0≤(r:ℝ)+t-s by linarith only [hr',hst'])]

theorem transport_paper_lattice_eventual:
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ), N ≤ r  →  r ≤ s  →  s ≤ t  → 
      let n:=r+s+t
      let R:=particleR n r
      let S:=particleR n s
      let K:=transportK r
      let u:=K*Real.sqrt R
      let v:=K*Real.sqrt S
      let a:=Real.sqrt R
      let b:=transportCorr r s t*Real.sqrt S
      let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
      let m₁:ℤ:=⌊2*u⌋
      let m₂:ℤ:=⌊2*v⌋
      ∀ (F Z:ℤ×ℤ → ℂ) (ρ:ℝ),0≤ρ → 
      (∀ p∈transportCenteredTriangle r s t,‖F p‖≤ρ) → 
      (∀ p∈transportRoundBox m₁ m₂,‖Z p‖≤ρ) → 
      (∀ p:ℤ×ℤ,|(p.1:ℝ)|≤u → |(p.2:ℝ)|≤v → F p=Z p) → 
      ‖(∑ p∈transportCenteredTriangle r s t,(transportMultiCenteredMass r s t p:ℂ)*F p)-
      (∑ p∈transportRoundBox m₁ m₂,(transportRoundedMass (transportGaussianMeasure a b c) m₁ m₂ p.1 p.2:ℂ)*Z p)‖≤
        ρ*(8+4*transportLocalConstant)*(r:ℝ)^(-(1/4:ℝ)):=by
  obtain ⟨N,hN,hwin⟩:=transport_window_eventual
  obtain ⟨M,hM,hrel⟩:=transport_local_relative_eventual
  let J:=⌈Real.exp 1⌉₊
  refine ⟨N+M+J+3,by omega,?_⟩
  intro r s t hr hrs hst
  dsimp only
  let n:=r+s+t
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let K:=transportK r
  let u:=K*Real.sqrt R
  let v:=K*Real.sqrt S
  let a:=Real.sqrt R
  let b:=transportCorr r s t*Real.sqrt S
  let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
  let m₁:ℤ:=⌊2*u⌋
  let m₂:ℤ:=⌊2*v⌋
  intro F Z ρ hρ hF hZ he
  have hr0:0<r:=by omega
  have hr1:1≤r:=by omega
  have hr':0<(r:ℝ):=by exact_mod_cast hr0
  have hr3:3≤(r:ℝ):=by exact_mod_cast (show 3≤r by omega)
  have hs0:0<s:=hr0.trans_le hrs
  have ht0:0<t:=hs0.trans_le hst
  have horder:=particleR_order hrs hst hr0
  have hR0:0<R:=by linarith only [horder.1,hr']
  have hS0:0<S:=hR0.trans_le horder.2.1
  have hR1:1≤R:=by linarith only [horder.1,hr3]
  have hS1:1≤S:=hR1.trans horder.2.1
  have hK:20≤K:=transportK_lower r ((Nat.le_ceil _).trans (by exact_mod_cast (show J≤r by omega)))
  have hK0:0≤K:=by linarith
  have hsR:1≤Real.sqrt R:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR1
  have hu:20≤u:=by unfold u; simpa only [mul_one] using mul_le_mul hK hsR (by norm_num:0≤(1:ℝ)) hK0
  have hsS:1≤Real.sqrt S:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hS1
  have hv:20≤v:=by unfold v; simpa only [mul_one] using mul_le_mul hK hsS (by norm_num:0≤(1:ℝ)) hK0
  have hm₁:u<(m₁:ℝ):=by have hh:=Int.lt_floor_add_one (2*u); linarith
  have hm₂:v<(m₂:ℝ):=by have hh:=Int.lt_floor_add_one (2*v); linarith
  have hRr:R≤(r:ℝ):=(transport_particleR_min hr0 (by omega:r<n)).2.1
  have hSs:S≤(s:ℝ):=(transport_particleR_min hs0 (by omega:s<n)).2.1
  have hTt:T≤(t:ℝ):=(transport_particleR_min ht0 (by omega:t<n)).2.1
  have hwinR:4*(12*u+1)≤R:= by simpa only [u,K,mul_assoc] using (hwin r (show N≤r by omega) R horder.1).2.1
  have hwinS:4*(12*v+1)≤S:= by simpa only [v,K,mul_assoc] using (hwin r (show N≤r by omega) S (horder.1.trans horder.2.1)).2.1
  have hur:u≤(r:ℝ)/2:=by linarith only [hRr,hwinR,hu]
  have hvs:v≤(s:ℝ)/2:=by linarith only [hSs,hwinS,hv]
  have huvt:u+v≤(t:ℝ)/2:=by linarith only [hwinR,hwinS,horder.2.1,horder.2.2,hTt]
  obtain ⟨ha,hc,haR,hbc,hac⟩:=transportCovariance_triangular (Real.sqrt R) (Real.sqrt S) (transportCorr r s t)
    (Real.sqrt_pos.2 hR0) (Real.sqrt_pos.2 hS0) (transportCorr_bound r s t hr0 hrs hst)
  have haR':a^2=R:=haR.trans (Real.sq_sqrt hR0.le)
  have hbc':b^2+c^2=S:=hbc.trans (Real.sq_sqrt hS0.le)
  have hcov:=transport_particleR_formula r s t hr0
  have hab:a*b= -(r:ℝ)*s/n:=hac.trans (transportCorr_covariance r s t hr0 hs0 ht0)
  obtain ⟨hδ,hδrate⟩:=hrel r (by omega)
  have HH:=transport_lattice_matching r s t hr0 hrs hst a b c K u v (by linarith) ha hc
    (haR'.trans hcov.1) (hbc'.trans hcov.2.1) hab m₁ m₂ (by linarith) (by linarith) hm₁ hm₂
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRr) hK0) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSs) hK0)
    hur hvs huvt F Z ρ hρ hF hZ he hδ
  have hlow:=transport_particleR_first_two r s t hr0 hrs hst
  have hs':0<(s:ℝ):=by exact_mod_cast hs0
  obtain ⟨h₁,h₂⟩:=transport_lattice_tail_rate r hr1 r R hr' hR0 hlow.1 u rfl (by linarith)
  obtain ⟨h₃,h₄⟩:=transport_lattice_tail_rate r hr1 s S hs' hS0 hlow.2 v rfl (by linarith)
  dsimp only at HH
  rw [haR',hbc'] at HH
  apply HH.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hρ
  have hslope:(r:ℝ)^(-(2:ℝ))≤(r:ℝ)^(-(1/4:ℝ)):=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) (by norm_num)
  rw [add_mul]
  linarith only [h₁,h₂,h₃,h₄,hδrate,hslope]
end YangEvenCuts
