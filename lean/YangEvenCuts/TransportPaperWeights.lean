import YangEvenCuts.TransportHeatCharacteristic
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem transport_paper_weighted_grid_eventual:
    ∃ N:ℕ, 1≤N ∧ ∀ (r s t:ℕ), N≤r → r≤s → s≤t →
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
      let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
      ∀ (w:Form (2*n) 2) (x y z:PlaneFock n) (ρ:ℝ)
      (H:TransportGridData w x y z r s t m₁ m₂ (12*K*Real.sqrt R) (12*K*Real.sqrt S) (12*K*Real.sqrt T) eps ρ),
      (∀ p:ℤ×ℤ, transportAllowed n r s t K 3 p →
        let d:=transportCentersToNat r s t p
        maxVolume (2*n) (2*d.1) (2*d.2.1) (2*d.2.2)≤ρ*Real.sqrt (yang d.1 d.2.1 d.2.2)) →
      ‖(∑ p∈transportCenteredTriangle r s t,(transportMultiCenteredMass r s t p:ℂ)*
        transportTruncatedGrid w x y z r s t K (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1) p)-
        transportGridHeatIntegral w x y z r s t m₁ m₂ a b c 1‖≤
        ρ*(8+4*transportLocalConstant)*(r:ℝ)^(-(1/4:ℝ)):=by
  obtain ⟨N,hN,hmat⟩:=transport_paper_lattice_eventual
  let J:=⌈Real.exp 1⌉₊
  refine ⟨N+J+3,by omega,?_⟩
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
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  intro w x y z ρ H hmax
  let f:=transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1
  let F:=transportTruncatedGrid w x y z r s t K f
  let Z:=fun p:ℤ×ℤ=>transportGrid (b:=r) (c:=s) (e:=t) w x y z m₁ m₂ p.1 p.2 f
  have hr0:0<r:=by omega
  have hr3:3≤(r:ℝ):=by exact_mod_cast (show 3≤r by omega)
  have hlog:Real.exp 1≤(r:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show J≤r by omega))
  have hK:20≤K:=transportK_lower r hlog
  have hK0:0≤K:=by linarith
  have horder:=particleR_order hrs hst hr0
  have hR1:1≤R:=by linarith only [horder.1,hr3]
  have hS1:1≤S:=hR1.trans horder.2.1
  have hsR:1≤Real.sqrt R:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR1
  have hsS:1≤Real.sqrt S:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hS1
  have hu:20≤u:=by unfold u; simpa only [mul_one] using mul_le_mul hK hsR (by norm_num:0≤(1:ℝ)) hK0
  have hv:20≤v:=by unfold v; simpa only [mul_one] using mul_le_mul hK hsS (by norm_num:0≤(1:ℝ)) hK0
  have hm₁:u≤(m₁:ℝ):=by have hh:=Int.lt_floor_add_one (2*u); linarith
  have hm₂:v≤(m₂:ℝ):=by have hh:=Int.lt_floor_add_one (2*v); linarith
  have hf:TransportFourierCost (transportBox eps) f 1:=transport_heat_one_cost a b c _
  have hF:∀ p∈transportCenteredTriangle r s t,‖F p‖≤ρ:=by
    intro p hp
    exact transport_truncated_grid_bound w x y z H K
      (by nlinarith [show 0≤K*Real.sqrt R by positivity]) (by nlinarith [show 0≤K*Real.sqrt S by positivity])
      (by nlinarith [show 0≤K*Real.sqrt T by positivity]) p f hf hmax
  have hZ:∀ p∈transportRoundBox m₁ m₂,‖Z p‖≤ρ:=by
    intro p hp
    exact (transportGrid_bound w x y z H p.1 p.2 f 1 hf).trans_eq (mul_one _)
  have hgood:∀ p:ℤ×ℤ,|(p.1:ℝ)|≤u → |(p.2:ℝ)|≤v → F p=Z p:=by
    intro p hp hq
    exact transport_truncated_grid_good r s t hr0 hrs hst w x y z K hK0 m₁ m₂ hm₁ hm₂ f p hp hq
  have hmatch:=hmat r s t (by omega) hrs hst F Z ρ H.hρ hF hZ hgood
  try dsimp only at hmatch
  rw [transport_heat_rounded_expectation w x y z r s t m₁ m₂ H.window.hm₁ H.window.hm₂ a b c]
  exact hmatch
end YangEvenCuts
