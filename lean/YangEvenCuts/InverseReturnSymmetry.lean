import YangEvenCuts.InverseQuarterTurn
import YangEvenCuts.InverseRotationLaw
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {d:ℕ}

theorem inverseReturn_complement (f:Reused.Fk (Fin d)) (hf:IsEvenFock f) (θ:ℝ):
    majoranaRotationReturn f (Real.pi/2-θ)=majoranaRotationReturn f θ:=by
  let x:=blockTensor f f
  change (⟪x,majoranaRotation d (Real.pi/2-θ) x⟫_ℂ).re=(⟪x,majoranaRotation d θ x⟫_ℂ).re
  rw [sub_eq_add_neg,←inverseRotation_add,←inverseRotation_star,mul_apply_eq_comp,
    ←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint]
  change (⟪star (majoranaRotation d (Real.pi/2)) x,star (majoranaRotation d θ) x⟫_ℂ).re=_
  rw [show star (majoranaRotation d (Real.pi/2)) x=x from inverseQuarter_even f hf]
  rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜:=ℂ) (majoranaRotation d θ x) x

theorem inverseReturn_small_angle (f:Reused.Fk (Fin d)) (hf:IsEvenFock f) (θ:ℝ) (hθ:0<θ) (hπ:θ<Real.pi/2):
    let B:=min (Real.sin θ^2) (Real.cos θ^2)
    0<B ∧ B≤1/2 ∧ majoranaRotationReturn f (Real.arcsin (Real.sqrt B))=majoranaRotationReturn f θ:=by
  let σ:=Real.sin θ
  let τ:=Real.cos θ
  have hs:0<σ:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc:0<τ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩
  have hh:σ^2+τ^2=1:=Real.sin_sq_add_cos_sq θ
  dsimp only
  rcases le_total (σ^2) (τ^2) with he|he
  · change 0<min (σ^2) (τ^2) ∧ min (σ^2) (τ^2)≤1/2 ∧ _
    rw [min_eq_left he,Real.sqrt_sq hs.le]
    change _ ∧ _ ∧ majoranaRotationReturn f (Real.arcsin (Real.sin θ))=_
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hπ.le]
    exact ⟨by positivity,by linarith,rfl⟩
  · change 0<min (σ^2) (τ^2) ∧ min (σ^2) (τ^2)≤1/2 ∧ _
    rw [min_eq_right he,Real.sqrt_sq hc.le]
    refine ⟨by positivity,by linarith,?_⟩
    have h:τ=Real.sin (Real.pi/2-θ):=(Real.sin_pi_div_two_sub θ).symm
    rw [h,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
    exact inverseReturn_complement f hf θ

end YangEvenCuts
