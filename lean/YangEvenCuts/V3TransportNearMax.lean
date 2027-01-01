import YangEvenCuts.TransportNear
import YangEvenCuts.TransportNearMax
import YangEvenCuts.V3TransportNear
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem v3Transport_nearmax_eventual :
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ),N≤r → r≤s → s≤t →
      ∀ hK:0≤transportK r,transportRhoMax r s t (transportK r) hK≤2:=by
  obtain ⟨N,hN,hnear⟩:=v3Transport_near_eventual
  obtain ⟨M,hM,hstep⟩:=transport_sorted_neighbor_eventual (1/44000) (by norm_num) (by norm_num)
  obtain ⟨P,hP⟩:=pairMode_pow_cutoff (1/4000) transportNearConstant (by norm_num) transportNearConstant_pos.le
  refine ⟨2*(N+M+P+1),by omega,?_⟩
  intro r s t hr hrs hst hK
  obtain ⟨a,b,c,hab,hbc,hsum,hρ,ha,hb,hc⟩:=hstep r s t (by omega) hrs hst hK
  have ha':transportAnchored 1 r a:=transport_anchor_step 0 r r a (by omega) (transport_anchor_zero r) ha.1 ha.2
  have hb':transportAnchored 1 s b:=transport_anchor_step 0 s s b (by omega) (transport_anchor_zero s) hb.1 hb.2
  have haR: (r:ℝ)≤2*(a:ℝ):=by
    have H: (9/10:ℝ)*r≤(a:ℝ):=(transport_anchor_coarse 1 r a (by omega) ha').1
    linarith only [H,show 0≤(r:ℝ) by positivity]
  have haR':r≤2*a:=by exact_mod_cast haR

  have hn:= (hnear a b c (by omega) hab hbc).2
  rw [←hρ]
  apply hn.trans
  have ha0:0<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
  have hsmall:transportNearConstant*(a:ℝ)^(-(1/4000:ℝ))≤1:=by
    rw [Real.rpow_neg ha0.le,←div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact hP a (by omega)
  linarith only [hsmall]
end YangEvenCuts
