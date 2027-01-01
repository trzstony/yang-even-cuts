import YangEvenCuts.TransportGridAnalytic
namespace YangEvenCuts
open scoped InnerProductSpace BigOperators
section
variable {n b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρmax:ℝ}
theorem transportGrid_clamped_first (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a b' ρ X Y:ℝ) (he:0<eps) (ha:0<a) (hb:0<b') (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤1) (hX:X < -(m₁:ℝ) ∨ (m₁:ℝ)<X):
    let L₁:=transportDerivativeCost*min eps a⁻¹
    let L₂:=transportDerivativeCost*min eps (b')⁻¹
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let f:=transportGaussianWeighted a b' ρ i j
    ‖transportGridError w x y z b c e m₁ m₂ (fun p=>(p.1:ℂ)) f X Y false‖≤ρmax*(M*L₁):=by
  dsimp only
  let L₁:=transportDerivativeCost*min eps a⁻¹
  let L₂:=transportDerivativeCost*min eps (b')⁻¹
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let f:=transportGaussianWeighted a b' ρ i j
  let G:=transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂
  have hL₁:0≤L₁:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr ha.le))
  have hL₂:0≤L₂:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr hb.le))
  have hM:0≤M:=by unfold M; positivity
  have h₁:TransportFourierCost (transportBox eps) (fun p=>(p.1:ℂ)*f p) (M*L₁):=by
    rw [show (fun p:ℝ × ℝ=>(p.1:ℂ)*f p)=(fun p=>(p.1:ℂ)^1*f p) by simp only [pow_one]]
    unfold f
    rw [transportGaussianWeighted_first]
    have hh:=transportCost_min_scale eps a b' ρ he ha hb hρ (i+1) j (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b' ρ (i+1) j) (transportGaussianCost^2*L₁^(i+1)*L₂^j) at hh
    rw [show transportGaussianCost^2*L₁^(i+1)*L₂^j=M*L₁ by unfold M; rw [pow_succ]; ring] at hh
    exact hh
  unfold transportGridError
  simp only [Bool.false_eq_true,if_false]
  exact transport_bilinear_clamped_first _ _ f m₁ m₂ G ρmax M L₁ X Y H.window.hm₁ H.hρ hM hL₁
    (fun i j g N hf=>transportGrid_bound w x y z H i j g N hf) h₁ hX

theorem transportGrid_clamped_second (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (a b' ρ X Y:ℝ) (he:0<eps) (ha:0<a) (hb:0<b') (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤1) (hY:Y < -(m₂:ℝ) ∨ (m₂:ℝ)<Y):
    let L₁:=transportDerivativeCost*min eps a⁻¹
    let L₂:=transportDerivativeCost*min eps (b')⁻¹
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let f:=transportGaussianWeighted a b' ρ i j
    ‖transportGridError w x y z b c e m₁ m₂ (fun p=>(p.2:ℂ)) f X Y true‖≤ρmax*(M*L₂):=by
  dsimp only
  let L₁:=transportDerivativeCost*min eps a⁻¹
  let L₂:=transportDerivativeCost*min eps (b')⁻¹
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  let f:=transportGaussianWeighted a b' ρ i j
  let G:=transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂
  have hL₁:0≤L₁:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr ha.le))
  have hL₂:0≤L₂:=mul_nonneg transportDerivativeCost_pos.le (le_min he.le (inv_nonneg.mpr hb.le))
  have hM:0≤M:=by unfold M; positivity
  have h₁:TransportFourierCost (transportBox eps) (fun p=>(p.2:ℂ)*f p) (M*L₂):=by
    rw [show (fun p:ℝ × ℝ=>(p.2:ℂ)*f p)=(fun p=>(p.2:ℂ)^1*f p) by simp only [pow_one]]
    unfold f
    rw [transportGaussianWeighted_second]
    have hh:=transportCost_min_scale eps a b' ρ he ha hb hρ i (j+1) (by omega)
    change TransportFourierCost _ (transportGaussianWeighted a b' ρ i (j+1)) (transportGaussianCost^2*L₁^i*L₂^(j+1)) at hh
    rw [show transportGaussianCost^2*L₁^i*L₂^(j+1)=M*L₂ by unfold M; rw [pow_succ]; ring] at hh
    exact hh
  unfold transportGridError
  simp only [if_true]
  have heq:(fun u=>transportInterp2 m₁ m₂ (fun i j=>G i j f) X u)=
      (fun u=>transportInterp2 m₂ m₁ (fun j i=>G i j f) u X):=funext (fun _=>transportInterp2_swap _ _ _ _ _)
  change ‖deriv (fun u=>transportInterp2 m₁ m₂ (fun i j=>G i j f) X u) Y+transportInterp2 m₁ m₂ _ X Y‖≤_
  rw [heq,transportInterp2_swap]
  exact transport_bilinear_clamped_first _ _ f m₂ m₁ (fun j i=>G i j) ρmax M L₂ Y X H.window.hm₂ H.hρ hM hL₂
    (fun j i g N hf=>transportGrid_bound w x y z H i j g N hf) h₁ hY
end
end YangEvenCuts
