import YangEvenCuts.TransportGridOrigin
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

noncomputable def transportPhysicalConstant:ℝ:=8+4*transportLocalConstant+1100*transportHeatConstant

theorem transportPhysicalConstant_pos:0<transportPhysicalConstant:=by
  unfold transportPhysicalConstant transportLocalConstant transportHeatConstant
  positivity [transportDerivativeCost_pos]

theorem transport_physical_estimate_eventual:
    ∃ N:ℕ,1≤N ∧ ∀ (r s t:ℕ),N≤r → r≤s → s≤t →
      let n:=r+s+t
      let R:=particleR n r
      let S:=particleR n s
      let T:=particleR n t
      let K:=transportK r
      let a:=Real.sqrt R
      let b:=transportCorr r s t*Real.sqrt S
      let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
      let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
      ∀ (hK:0≤K) (w:Form (2*n) 2) (x y z:PlaneFock n),
        IsUnit w →
        gradeProject (2*n) (2*r) x=x → gradeProject (2*n) (2*s) y=y → gradeProject (2*n) (2*t) z=z →
        pairCentralProj (twoFormLower w) R eps x=x →
        pairCentralProj (twoFormLower w) S eps y=y →
        pairCentralProj (twoFormLower w) T eps z=z →
        ‖x‖≤1 → ‖y‖≤1 → ‖z‖≤1 →
        ‖(∫ u,transportVolumeRandom r s t w x y z K u ∂transportGaussianMeasure a b c)-
          fullVolume x y z/(Real.sqrt (yang r s t):ℂ)‖≤
          transportPhysicalConstant*transportRhoMax r s t K hK*(r:ℝ)^(-(1/4000:ℝ)):=by
  obtain ⟨N,hN,hmat⟩:=transport_paper_weighted_grid_eventual
  obtain ⟨M,hM,hwin⟩:=transport_grid_window_eventual
  let J:=⌈Real.exp 1⌉₊
  refine ⟨N+M+J+3,by omega,?_⟩
  intro r s t hr hrs hst
  dsimp only
  let n:=r+s+t
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let K:=transportK r
  let a:=Real.sqrt R
  let b:=transportCorr r s t*Real.sqrt S
  let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
  let eps:ℝ:=(r:ℝ)^(-(1/1200:ℝ))
  let m₁:ℤ:=⌊2*K*Real.sqrt R⌋
  let m₂:ℤ:=⌊2*K*Real.sqrt S⌋
  intro hK w x y z hw hx hy hz hxC hyC hzC hnx hny hnz
  let ρ:=transportRhoMax r s t K hK
  have hr0:0<r:=by omega
  have hlog:Real.exp 1≤(r:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show J≤r by omega))
  have H0:=hwin r s t (by omega) hrs hst
  have hm₁:(m₁:ℝ)≤2*K*Real.sqrt R:=Int.floor_le _
  have hm₂:(m₂:ℝ)≤2*K*Real.sqrt S:=Int.floor_le _
  have H:=transport_neighbor_grid_data r s t hr0 hrs hst K hK eps m₁ m₂ hm₁ hm₂ H0 w x y z hw hx hy hz hxC hyC hzC hnx hny hnz
  have hh:=hmat r s t (by omega) hrs hst w x y z ρ (by simpa only [m₁,m₂,K,R,S,mul_assoc] using H) (transport_neighbor_allowed_bound r s t K hK eps m₁ m₂ H0)
  have hheat:=transport_paper_heat r s t (by omega) hrs hst hlog w x y z ρ H
  dsimp only at hheat
  rw [transport_grid_origin w x y z m₁ m₂ H0.hm₁ H0.hm₂] at hheat
  rw [transport_volume_actual_expectation r s t hr0 (by omega) (by omega) w x y z K a b c hx hy hz]
  have htri:=dist_triangle
    (∑ p∈transportCenteredTriangle r s t,(transportMultiCenteredMass r s t p:ℂ)*
      transportTruncatedGrid w x y z r s t K (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1) p)
    (transportGridHeatIntegral w x y z r s t m₁ m₂ a b c 1)
    (fullVolume x y z/(Real.sqrt (yang r s t):ℂ))
  simp only [dist_eq_norm] at htri
  apply htri.trans
  have hh' : ‖(∑ p∈transportCenteredTriangle r s t,(transportMultiCenteredMass r s t p:ℂ)*
      transportTruncatedGrid w x y z r s t K (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1) p)-
      transportGridHeatIntegral w x y z r s t m₁ m₂ a b c 1‖≤ρ*(8+4*transportLocalConstant)*(r:ℝ)^(-(1/4:ℝ)):=by
    simpa only [m₁,m₂,K,R,S,mul_assoc] using hh
  apply (add_le_add hh' hheat).trans
  have hρ:0≤ρ:=H.hρ
  have hC:0≤8+4*transportLocalConstant:=by unfold transportLocalConstant; positivity
  have hpow:(r:ℝ)^(-(1/4:ℝ))≤(r:ℝ)^(-(1/4000:ℝ)):=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤r by omega)) (by norm_num)
  have hbound:=mul_le_mul_of_nonneg_left hpow (mul_nonneg hρ hC)
  unfold transportPhysicalConstant
  linarith only [hbound]
end YangEvenCuts
