import YangEvenCuts.TransportNeighborDrift
import YangEvenCuts.TransportSort
namespace YangEvenCuts
set_option maxHeartbeats 350000

theorem transport_sorted_neighbor_eventual (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1):
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ), N≤r → r≤s → s≤t → ∀ hK:0≤transportK r,
      ∃ a b c:ℕ,a≤b ∧ b≤c ∧ a+b+c=r+s+t ∧
        transportRho a b c=transportRhoMax r s t (transportK r) hK ∧
        ((1-δ)*r≤(a:ℝ) ∧ (a:ℝ)≤(1+δ)*r) ∧
        ((1-δ)*s≤(b:ℝ) ∧ (b:ℝ)≤(1+δ)*s) ∧
        ((1-δ)*t≤(c:ℝ) ∧ (c:ℝ)≤(1+δ)*t):=by
  obtain ⟨N,hN,hdrift⟩:=transport_neighbor_drift_bound δ hδ
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst hK
  obtain ⟨p,hp,hmax⟩:=transportRhoMax_attained r s t (transportK r) hK
  let d:=transportCentersToNat r s t p
  obtain ⟨hn,h₁,h₂,h₃⟩:=hdrift r s t hr hrs hst p hp
  have h₁':(1-δ)*r≤(d.1:ℝ) ∧ (d.1:ℝ)≤(1+δ)*r:=by
    obtain ⟨h,h'⟩:=abs_le.mp h₁
    constructor <;> linarith only [h,h']
  have h₂':(1-δ)*s≤(d.2.1:ℝ) ∧ (d.2.1:ℝ)≤(1+δ)*s:=by
    obtain ⟨h,h'⟩:=abs_le.mp h₂
    constructor <;> linarith only [h,h']
  have h₃':(1-δ)*t≤(d.2.2:ℝ) ∧ (d.2.2:ℝ)≤(1+δ)*t:=by
    obtain ⟨h,h'⟩:=abs_le.mp h₃
    constructor <;> linarith only [h,h']
  obtain ⟨a,b,c,hab,hbc,hsum,hρ,ha,hb,hc⟩:=transport_sort_bounds r s t d.1 d.2.1 d.2.2 hrs hst
    (1-δ) (1+δ) (by linarith) (by linarith) h₁' h₂' h₃'
  exact ⟨a,b,c,hab,hbc,hsum.trans hn,hρ.trans hmax,ha,hb,hc⟩
end YangEvenCuts
