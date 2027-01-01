import YangEvenCuts.TransportNearNumeric
import YangEvenCuts.TransportAnchoredDrift
import YangEvenCuts.TransportNear
import YangEvenCuts.V3TransportComparison
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem v3Transport_near_eventual :
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ), N≤r → r≤s → s≤t →
      1≤transportRho r s t ∧ transportRho r s t≤1+transportNearConstant*(r:ℝ)^(-(1/4000:ℝ)):=by
  obtain ⟨N,hN,hcmp⟩:=v3Transport_comparison_eventual
  obtain ⟨M,hM,hstep⟩:=transport_sorted_neighbor_eventual (1/44000) (by norm_num) (by norm_num)
  obtain ⟨P,hP,hsmall⟩:=transport_iteration_small
  refine ⟨2*(N+M+P+1),by omega,?_⟩
  intro r s t hr hrs hst
  have hr0:0<r:=by omega
  have hr1:1≤r:=by omega
  let α:=transportIterationCoefficient*(r:ℝ)^(-(1/4000:ℝ))
  let B:=transportTerminalConstant*(r:ℝ)^(1/4:ℝ)
  have hα:0≤α:=by unfold α; positivity [transportIterationCoefficient_pos]
  have hα1:α≤1/2:=hsmall r (by omega)
  have hB:0≤B:=by unfold B transportTerminalConstant; positivity
  have haux (k:ℕ) (hk:k≤1100) :
      ∀ a b c:ℕ,a≤b→b≤c→transportAnchored (1100-k) r a→transportAnchored (1100-k) s b→
        transportAnchored (1100-k) t c→transportRho a b c≤1+2*α+α^k*B:=by
    induction k with
    | zero =>
      intro a b c hab hbc ha hb hc
      obtain ⟨ha₁,ha₂⟩:=transport_anchor_coarse _ r a (by omega) ha
      have haR:(r:ℝ)/2≤(a:ℝ):=by linarith [show 0≤(r:ℝ) by positivity]
      have ha0:0<a:=by
        have h:0<(a:ℝ):=by linarith [show 0<(r:ℝ) by exact_mod_cast hr0]
        exact_mod_cast h
      have hterm:=transport_terminal_entropy r a b c hr0 ha0 hab hbc (by linarith [show 0≤(r:ℝ) by positivity])
      change transportRho a b c≤B at hterm
      rw [pow_zero,one_mul]
      linarith only [hterm,hα]
    | succ k ih =>
      intro a b c hab hbc ha hb hc
      let j:=1100-(k+1)
      have hj:j≤1100:=by omega
      have hca:=transport_anchor_coarse _ r a hj ha
      have haR:(r:ℝ)/2≤(a:ℝ):=by linarith [hca.1,show 0≤(r:ℝ) by positivity]
      have hAr: (r:ℝ)≤2*(a:ℝ):=by linarith
      have hAr':r≤2*a:=by exact_mod_cast hAr
      have haN:N≤a:=by omega
      have haM:M≤a:=by omega

      have hK:0≤transportK a:=by unfold transportK; positivity
      obtain ⟨x,y,z,hxy,hyz,hxyz,hρ,hx,hy,hz⟩:=hstep a b c haM hab hbc hK
      have hjk:j+1=1100-k:=by omega
      have hx':transportAnchored (1100-k) r x:=by rw [←hjk]; exact transport_anchor_step j r a x hj ha hx.1 hx.2
      have hy':transportAnchored (1100-k) s y:=by rw [←hjk]; exact transport_anchor_step j s b y hj hb hy.1 hy.2
      have hz':transportAnchored (1100-k) t z:=by rw [←hjk]; exact transport_anchor_step j t c z hj hc hz.1 hz.2
      have hh:=hcmp a b c haN hab hbc hK
      rw [←hρ] at hh
      have hrate:=transport_iteration_rate r a hr0 haR
      change transportComparisonConstant*(a:ℝ)^(-(1/4000:ℝ))≤α at hrate
      have hρ0:0≤transportRho x y z:=(by norm_num:0≤(1:ℝ)).trans (transportRho_one_le x y z)
      have hcur:transportRho a b c≤1+α*transportRho x y z:=
        hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right hrate hρ0) 1)
      have hind:=ih (by omega) x y z hxy hyz hx' hy' hz'
      have hmul:=mul_le_mul_of_nonneg_left hind hα
      have hαsmall:α*(1+2*α)≤2*α:=by nlinarith [mul_nonneg hα (show 0≤1-2*α by linarith)]
      rw [pow_succ]
      nlinarith only [hcur,hmul,hαsmall]
  have hf:=haux 1100 le_rfl r s t hrs hst
    (by simpa only [Nat.sub_self] using transport_anchor_zero r)
    (by simpa only [Nat.sub_self] using transport_anchor_zero s)
    (by simpa only [Nat.sub_self] using transport_anchor_zero t)
  have ht:=transport_terminal_rate r (by exact_mod_cast hr1) transportIterationCoefficient transportTerminalConstant
    transportIterationCoefficient_pos.le (by unfold transportTerminalConstant; positivity)
  change α^1100*B≤transportIterationCoefficient^1100*transportTerminalConstant*(r:ℝ)^(-(1/4000:ℝ)) at ht
  refine ⟨transportRho_one_le r s t, hf.trans ?_⟩
  unfold α transportNearConstant
  change 1+2*(transportIterationCoefficient*(r:ℝ)^(-(1/4000:ℝ)))+α^1100*B≤_
  nlinarith only [ht]
end YangEvenCuts
