import YangEvenCuts.TransportGridEdges
import YangEvenCuts.TransportGaussianEdge
namespace YangEvenCuts
open scoped InnerProductSpace BigOperators
section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρmax:ℝ}

noncomputable def transportGridError (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (v:TransportSymbol) (f:TransportSymbol) (X Y:ℝ) (k:Bool):ℂ:=
  let G:=transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂
  (if k then deriv (fun u=>transportInterp2 m₁ m₂ (fun i j=>G i j f) X u) Y
   else deriv (fun u=>transportInterp2 m₁ m₂ (fun i j=>G i j f) u Y) X)+
  transportInterp2 m₁ m₂ (fun i j=>G i j (fun p=>v p*f p)) X Y

theorem transportGrid_gaussian_first (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a b' ρ X Y:ℝ) (he:0<eps) (ha:0<a) (hb:0<b') (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤1) (l:ℤ)
    (hm₁:-(m₁:ℝ)<X) (hm₂:X<m₁) (hi:(l:ℝ)<X) (hi':X<(l:ℝ)+1):
    let L₁:=transportDerivativeCost*min eps a⁻¹
    let L₂:=transportDerivativeCost*min eps (b')⁻¹
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let f:=transportGaussianWeighted a b' ρ i j
    let δ:=ρmax*(752*W₁*Real.sqrt eps/particleR n b+752*W₃*Real.sqrt eps/particleR n e)
    ‖transportGridError w x y z b c e m₁ m₂ (fun p=>(p.1:ℂ)) f X Y false‖≤
      δ*M*(1+L₁)+2*ρmax*(M*L₁^2)*Real.exp transportDerivativeCost:=by
  dsimp only
  let L₁:=transportDerivativeCost*min eps a⁻¹
  let L₂:=transportDerivativeCost*min eps (b')⁻¹
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let f:=transportGaussianWeighted a b' ρ i j
  let G:=transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂
  have hl : -m₁ ≤ l:=by
    have hm:(-(m₁:ℝ)) < (l:ℝ)+1:=hm₁.trans hi'
    exact Int.lt_add_one_iff.mp (by exact_mod_cast hm)
  have hl' : l < m₁:=by exact_mod_cast hi.trans hm₂
  have hedge:=fun j=>transportGrid_edge_first w x y z H l j hl hl'
  have he1:eps≤1:=by linarith [H.window.hwb.heps1]
  have hL₁:0≤L₁:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr ha.le))
  have hv:TransportFourierCost (transportBox eps) (fun p=>(p.1:ℂ)) transportDerivativeCost:=by
    apply transportCost_mono (transportCost_coord_small_first (transportBox eps) eps he (fun p hp=>hp.1))
    calc
      eps*transportLinearCost≤1*transportLinearCost:=mul_le_mul_of_nonneg_right he1 transportLinearCost_nonneg
      _≤transportDerivativeCost:=by simpa [transportDerivativeCost] using le_max_right (2:ℝ) transportLinearCost
  have hf:TransportFourierCost (transportBox eps) f M:=transportCost_min_scale eps a b' ρ he ha hb hρ i j (by omega)
  have h₁:TransportFourierCost (transportBox eps) (fun p=>(p.1:ℂ)*f p) (M*L₁):=by
    rw [show (fun p:ℝ × ℝ=>(p.1:ℂ)*f p)=(fun p=>(p.1:ℂ)^1*f p) by simp only [pow_one]]
    unfold f
    rw [transportGaussianWeighted_first]
    have hh:=transportCost_min_scale eps a b' ρ he ha hb hρ (i+1) j (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b' ρ (i+1) j) (transportGaussianCost^2*L₁^(i+1)*L₂^j) at hh
    rw [show transportGaussianCost^2*L₁^(i+1)*L₂^j=M*L₁ by unfold M; rw [pow_succ]; ring] at hh
    exact hh
  have h₂:TransportFourierCost (transportBox eps) (fun p=>(p.1:ℂ)^2*f p) (M*L₁^2):=by
    unfold f
    rw [transportGaussianWeighted_first]
    have hh:=transportCost_min_scale eps a b' ρ he ha hb hρ (i+2) j (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b' ρ (i+2) j) (transportGaussianCost^2*L₁^(i+2)*L₂^j) at hh
    rw [show transportGaussianCost^2*L₁^(i+2)*L₂^j=M*L₁^2 by unfold M; rw [pow_add]; ring] at hh
    exact hh
  unfold transportGridError
  simp only [Bool.false_eq_true,if_false]
  exact transport_bilinear_error_first _ _ f m₁ m₂ G ρmax _ M L₁ transportDerivativeCost X Y l hedge hv hf h₁ h₂ hL₁ hm₁ hm₂ hi hi'

theorem transportGrid_gaussian_second (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a b' ρ X Y:ℝ) (he:0<eps) (ha:0<a) (hb:0<b') (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤1) (l:ℤ)
    (hm₁:-(m₂:ℝ)<Y) (hm₂:Y<m₂) (hi:(l:ℝ)<Y) (hi':Y<(l:ℝ)+1):
    let L₁:=transportDerivativeCost*min eps a⁻¹
    let L₂:=transportDerivativeCost*min eps (b')⁻¹
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let f:=transportGaussianWeighted a b' ρ i j
    let δ:=ρmax*(752*W₂*Real.sqrt eps/particleR n c+752*W₃*Real.sqrt eps/particleR n e)
    ‖transportGridError w x y z b c e m₁ m₂ (fun p=>(p.2:ℂ)) f X Y true‖≤
      δ*M*(1+L₂)+2*ρmax*(M*L₂^2)*Real.exp transportDerivativeCost:=by
  dsimp only
  let L₁:=transportDerivativeCost*min eps a⁻¹
  let L₂:=transportDerivativeCost*min eps (b')⁻¹
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let f:=transportGaussianWeighted a b' ρ i j
  let G:=transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂
  have hl : -m₂ ≤ l:=by
    have hm:(-(m₂:ℝ)) < (l:ℝ)+1:=hm₁.trans hi'
    exact Int.lt_add_one_iff.mp (by exact_mod_cast hm)
  have hl' : l < m₂:=by exact_mod_cast hi.trans hm₂
  have hedge:=fun i=>transportGrid_edge_second w x y z H i l hl hl'
  have he1:eps≤1:=by linarith [H.window.hwb.heps1]
  have hL₂:0≤L₂:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr hb.le))
  have hv:TransportFourierCost (transportBox eps) (fun p=>(p.2:ℂ)) transportDerivativeCost:=by
    apply transportCost_mono (transportCost_coord_small_second (transportBox eps) eps he (fun p hp=>hp.2))
    calc
      eps*transportLinearCost≤1*transportLinearCost:=mul_le_mul_of_nonneg_right he1 transportLinearCost_nonneg
      _≤transportDerivativeCost:=by simpa [transportDerivativeCost] using le_max_right (2:ℝ) transportLinearCost
  have hf:TransportFourierCost (transportBox eps) f M:=transportCost_min_scale eps a b' ρ he ha hb hρ i j (by omega)
  have h₁:TransportFourierCost (transportBox eps) (fun p=>(p.2:ℂ)*f p) (M*L₂):=by
    rw [show (fun p:ℝ × ℝ=>(p.2:ℂ)*f p)=(fun p=>(p.2:ℂ)^1*f p) by simp only [pow_one]]
    unfold f
    rw [transportGaussianWeighted_second]
    have hh:=transportCost_min_scale eps a b' ρ he ha hb hρ i (j+1) (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b' ρ i (j+1)) (transportGaussianCost^2*L₁^i*L₂^(j+1)) at hh
    rw [show transportGaussianCost^2*L₁^i*L₂^(j+1)=M*L₂ by unfold M; rw [pow_succ]; ring] at hh
    exact hh
  have h₂:TransportFourierCost (transportBox eps) (fun p=>(p.2:ℂ)^2*f p) (M*L₂^2):=by
    unfold f
    rw [transportGaussianWeighted_second]
    have hh:=transportCost_min_scale eps a b' ρ he ha hb hρ i (j+2) (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b' ρ i (j+2)) (transportGaussianCost^2*L₁^i*L₂^(j+2)) at hh
    rw [show transportGaussianCost^2*L₁^i*L₂^(j+2)=M*L₂^2 by unfold M; rw [pow_add]; ring] at hh
    exact hh
  unfold transportGridError
  simp only [if_true]
  exact transport_bilinear_error_second _ _ f m₁ m₂ G ρmax _ M L₂ transportDerivativeCost X Y l hedge hv hf h₁ h₂ hL₂ hm₁ hm₂ hi hi'

end
end YangEvenCuts
