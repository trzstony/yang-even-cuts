import YangEvenCuts.InverseAttenuation
import YangEvenCuts.MajoranaSmallAngleSelection
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverse_history_sin_sq (θ:ℝ) (hθ:0<θ) (hθπ:θ ≤ Real.pi/4) (j:ℕ):
    let u:=Real.sin θ^2*Real.exp (-(j:ℝ)*smallAngleDecay θ)
    Real.sin (smallAngleAt θ j)^2=2*u-u^2:=by
  let a:=Real.sin θ*Real.cos θ^j
  have hc:0<Real.cos θ:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hs:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have ha:0 ≤ a:=mul_nonneg hs.le (pow_nonneg hc.le _)
  have ha1:a ≤ 1:=by
    unfold a
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le (Real.cos_le_one _)) hs.le).trans (by simpa using Real.sin_le_one θ)
  have hex:Real.exp (-(j:ℝ)*smallAngleDecay θ)=Real.cos θ^(2*j):=by
    unfold smallAngleDecay
    rw [show -(j:ℝ)*(-2*Real.log (Real.cos θ))=(↑(2*j):ℝ)*Real.log (Real.cos θ) by push_cast; ring,
      ←Real.log_pow,Real.exp_log (pow_pos hc _)]
  have ha2:a^2=Real.sin θ^2*Real.exp (-(j:ℝ)*smallAngleDecay θ):=by
    rw [hex,pow_mul]
    unfold a
    rw [mul_pow,←pow_mul,Nat.mul_comm j 2,←pow_mul]
  dsimp only
  rw [←ha2,smallAngleAt,smallAngleAt_sin_sq a ha ha1]
  ring

theorem inverse_history_angle_parameter (θ:ℝ) (hθ:0<θ) (hθπ:θ ≤ Real.pi/4) (j:ℕ)
    (u:ℝ) (hu:u=Real.sin θ^2*Real.exp (-(j:ℝ)*smallAngleDecay θ)) (hu0:0<u) (hu1:u ≤ 1/2):
    let h:ℝ:=(2*u-u^2)/(1-u)^2
    0<h ∧ u ≤ h ∧ h ≤ 8*u ∧ inverseAngle h=smallAngleAt θ j:=by
  let h:ℝ:=(2*u-u^2)/(1-u)^2
  have hv:0<1-u:=by linarith
  have hh:0<h:=by
    unfold h
    apply div_pos
    · nlinarith [mul_pos hu0 (show 0<2-u by linarith)]
    · positivity
  have hlo:u ≤ h:=by
    apply (le_div_iff₀ (sq_pos_of_pos hv)).2
    nlinarith [mul_nonneg hu0.le (mul_nonneg hu0.le (show 0 ≤ 1-u by linarith))]
  have hhi:h ≤ 8*u:=by
    apply (div_le_iff₀ (sq_pos_of_pos hv)).2
    have he:(1/4:ℝ) ≤ (1-u)^2:=by nlinarith [sq_nonneg (1/2-u)]
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 8*u by positivity),sq_nonneg u]
  have hs:Real.sin (smallAngleAt θ j)^2=2*u-u^2:=by rw [hu]; exact inverse_history_sin_sq θ hθ hθπ j
  have hc:Real.cos (smallAngleAt θ j)^2=(1-u)^2:=by nlinarith [Real.sin_sq_add_cos_sq (smallAngleAt θ j)]
  have hr:=smallAngleAt_range θ hθ hθπ j
  have hr':smallAngleAt θ j<Real.pi/2:=by
    rcases eq_or_lt_of_le hr.2 with H|H
    · rw [H,Real.cos_pi_div_two,zero_pow (by decide)] at hc
      nlinarith [sq_pos_of_pos hv]
    · exact H
  have he:Real.tan (smallAngleAt θ j)^2=h:=by
    unfold h
    rw [Real.tan_eq_sin_div_cos,div_pow,hs,hc]
  have hf:Real.sqrt h=Real.tan (smallAngleAt θ j):=by
    rw [←he,Real.sqrt_sq (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hr.1 hr.2)]
  refine ⟨hh,hlo,hhi,?_⟩
  unfold inverseAngle
  rw [hf,Real.arctan_tan (by linarith [Real.pi_pos,hr.1]) hr']

end YangEvenCuts
