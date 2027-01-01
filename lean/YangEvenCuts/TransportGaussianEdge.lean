import YangEvenCuts.TransportGaussianMinScale
import YangEvenCuts.TransportEdgeError
namespace YangEvenCuts

noncomputable def transportGaussianWeighted (a b ρ:ℝ) (i j:ℕ):TransportSymbol:=
  fun p=>(p.1:ℂ)^i*(p.2:ℂ)^j*transportGaussianSymbol a b ρ p

theorem transportGaussianWeighted_first (a b ρ:ℝ) (i j k:ℕ):
    (fun p=>(p.1:ℂ)^k*transportGaussianWeighted a b ρ i j p)=transportGaussianWeighted a b ρ (i+k) j:=by
  funext p
  unfold transportGaussianWeighted
  rw [pow_add]
  ring

theorem transportGaussianWeighted_second (a b ρ:ℝ) (i j k:ℕ):
    (fun p=>(p.2:ℂ)^k*transportGaussianWeighted a b ρ i j p)=transportGaussianWeighted a b ρ i (j+k):=by
  funext p
  unfold transportGaussianWeighted
  rw [pow_add]
  ring

attribute [local irreducible] TransportFourierCost transportGaussianSymbol
set_option maxHeartbeats 400000 in
theorem transportGaussian_edge_first (eps a b ρ ρmax δ t:ℝ) (he:0<eps) (he1:eps≤1)
    (ha:0<a) (hb:0<b) (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤1) (F G:TransportSymbolFunctional)
    (h:TransportEdgeHyp (transportBox eps) (fun p=>(p.1:ℂ)) F G ρmax δ)
    (ht:0≤t) (ht1:t≤1):
    let L₁:=transportDerivativeCost*min eps a⁻¹
    let L₂:=transportDerivativeCost*min eps b⁻¹
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let f:=transportGaussianWeighted a b ρ i j
    ‖G f-F f+(((1-t:ℝ):ℂ)*F (fun p=>(p.1:ℂ)*f p)+(t:ℂ)*G (fun p=>(p.1:ℂ)*f p))‖≤
      δ*M*(1+L₁)+2*ρmax*(M*L₁^2)*Real.exp transportDerivativeCost:=by
  dsimp only
  let L₁:=transportDerivativeCost*min eps a⁻¹
  let L₂:=transportDerivativeCost*min eps b⁻¹
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let f:=transportGaussianWeighted a b ρ i j
  have hL₁:0≤L₁:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr ha.le))
  have hL₂:0≤L₂:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr hb.le))
  have hM:0≤M:=by unfold M; positivity
  have hv:TransportFourierCost (transportBox eps) (fun p=>(p.1:ℂ)) transportDerivativeCost:=by
    apply transportCost_mono (transportCost_coord_small_first (transportBox eps) eps he (fun p hp=>hp.1))
    calc
      eps*transportLinearCost≤1*transportLinearCost:=mul_le_mul_of_nonneg_right he1 transportLinearCost_nonneg
      _≤transportDerivativeCost:=by simpa [transportDerivativeCost] using le_max_right (2:ℝ) transportLinearCost
  have hf:TransportFourierCost (transportBox eps) f M:=transportCost_min_scale eps a b ρ he ha hb hρ i j (by omega)
  have h₁:TransportFourierCost (transportBox eps) (fun p=>(p.1:ℂ)*f p) (M*L₁):=by
    rw [show (fun p:ℝ × ℝ=>(p.1:ℂ)*f p)=(fun p=>(p.1:ℂ)^1*f p) by simp only [pow_one]]
    unfold f
    rw [transportGaussianWeighted_first]
    have hh:=transportCost_min_scale eps a b ρ he ha hb hρ (i+1) j (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b ρ (i+1) j) (transportGaussianCost^2*L₁^(i+1)*L₂^j) at hh
    rw [show transportGaussianCost^2*L₁^(i+1)*L₂^j=M*L₁ by unfold M; rw [pow_succ]; ring] at hh
    exact hh
  have h₂:TransportFourierCost (transportBox eps) (fun p=>(p.1:ℂ)^2*f p) (M*L₁^2):=by
    unfold f
    rw [transportGaussianWeighted_first]
    have hh:=transportCost_min_scale eps a b ρ he ha hb hρ (i+2) j (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b ρ (i+2) j) (transportGaussianCost^2*L₁^(i+2)*L₂^j) at hh
    rw [show transportGaussianCost^2*L₁^(i+2)*L₂^j=M*L₁^2 by unfold M; rw [pow_add]; ring] at hh
    exact hh
  exact transport_edge_error _ _ f F G ρmax δ M L₁ transportDerivativeCost t h hv hf h₁ h₂ hL₁ ht ht1
set_option maxHeartbeats 400000 in
theorem transportGaussian_edge_second (eps a b ρ ρmax δ t:ℝ) (he:0<eps) (he1:eps≤1)
    (ha:0<a) (hb:0<b) (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤1) (F G:TransportSymbolFunctional)
    (h:TransportEdgeHyp (transportBox eps) (fun p=>(p.2:ℂ)) F G ρmax δ)
    (ht:0≤t) (ht1:t≤1):
    let L₁:=transportDerivativeCost*min eps a⁻¹
    let L₂:=transportDerivativeCost*min eps b⁻¹
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let f:=transportGaussianWeighted a b ρ i j
    ‖G f-F f+(((1-t:ℝ):ℂ)*F (fun p=>(p.2:ℂ)*f p)+(t:ℂ)*G (fun p=>(p.2:ℂ)*f p))‖≤
      δ*M*(1+L₂)+2*ρmax*(M*L₂^2)*Real.exp transportDerivativeCost:=by
  dsimp only
  let L₁:=transportDerivativeCost*min eps a⁻¹
  let L₂:=transportDerivativeCost*min eps b⁻¹
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let f:=transportGaussianWeighted a b ρ i j
  have hL₁:0≤L₁:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr ha.le))
  have hL₂:0≤L₂:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr hb.le))
  have hM:0≤M:=by unfold M; positivity
  have hv:TransportFourierCost (transportBox eps) (fun p=>(p.2:ℂ)) transportDerivativeCost:=by
    apply transportCost_mono (transportCost_coord_small_second (transportBox eps) eps he (fun p hp=>hp.2))
    calc
      eps*transportLinearCost≤1*transportLinearCost:=mul_le_mul_of_nonneg_right he1 transportLinearCost_nonneg
      _≤transportDerivativeCost:=by simpa [transportDerivativeCost] using le_max_right (2:ℝ) transportLinearCost
  have hf:TransportFourierCost (transportBox eps) f M:=transportCost_min_scale eps a b ρ he ha hb hρ i j (by omega)
  have h₁:TransportFourierCost (transportBox eps) (fun p=>(p.2:ℂ)*f p) (M*L₂):=by
    rw [show (fun p:ℝ × ℝ=>(p.2:ℂ)*f p)=(fun p=>(p.2:ℂ)^1*f p) by simp only [pow_one]]
    unfold f
    rw [transportGaussianWeighted_second]
    have hh:=transportCost_min_scale eps a b ρ he ha hb hρ i (j+1) (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b ρ i (j+1)) (transportGaussianCost^2*L₁^i*L₂^(j+1)) at hh
    rw [show transportGaussianCost^2*L₁^i*L₂^(j+1)=M*L₂ by unfold M; rw [pow_succ]; ring] at hh
    exact hh
  have h₂:TransportFourierCost (transportBox eps) (fun p=>(p.2:ℂ)^2*f p) (M*L₂^2):=by
    unfold f
    rw [transportGaussianWeighted_second]
    have hh:=transportCost_min_scale eps a b ρ he ha hb hρ i (j+2) (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b ρ i (j+2)) (transportGaussianCost^2*L₁^i*L₂^(j+2)) at hh
    rw [show transportGaussianCost^2*L₁^i*L₂^(j+2)=M*L₂^2 by unfold M; rw [pow_add]; ring] at hh
    exact hh
  exact transport_edge_error _ _ f F G ρmax δ M L₂ transportDerivativeCost t h hv hf h₁ h₂ hL₂ ht ht1
end YangEvenCuts
