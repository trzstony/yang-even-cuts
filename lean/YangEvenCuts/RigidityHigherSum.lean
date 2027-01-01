import YangEvenCuts.RigidityShiftSum
import YangEvenCuts.RigidityScalar
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000

theorem rigidity_weighted_band (m j:ℕ) (S:Finset (ℕ×ℕ)) (w y z:ℕ→ℝ)
    (hw:∀ k,0≤w k) (hy:∀ k,0≤y k) (hz:∀ k,0≤z k)
    (hy1:∑ k∈Finset.range m,y k^2=1) (hz1:∑ k∈Finset.range m,z k^2=1)
    (hf:∀ i∈S,i.1< m∧i.2< m∧i.1≤ i.2+j∧i.2≤ i.1+j)
    (Δ:ℝ) (hΔ:0≤Δ) (H:∑ k∈Finset.range m,w k*(y k^2+z k^2)≤18*Δ):
    ∑ i∈S,(Real.sqrt (w i.1)+Real.sqrt (w i.2))*y i.1*z i.2≤
      (2*(j:ℝ)+1)*6*Real.sqrt Δ:=by
  let A:=∑ k∈Finset.range m,w k*y k^2
  let B:=∑ k∈Finset.range m,w k*z k^2
  have hA:0≤A:=Finset.sum_nonneg (fun k _=>mul_nonneg (hw k) (sq_nonneg _))
  have hB:0≤B:=Finset.sum_nonneg (fun k _=>mul_nonneg (hw k) (sq_nonneg _))
  have HAB:A+B≤18*Δ:=by simpa only [A,B,mul_add,Finset.sum_add_distrib] using H
  have HA:=rigidity_band_sum m j S (fun k=>Real.sqrt (w k)*y k) z (fun k=>mul_nonneg (Real.sqrt_nonneg _) (hy k)) hz hf
  have HB:=rigidity_band_sum m j S y (fun k=>Real.sqrt (w k)*z k) hy (fun k=>mul_nonneg (Real.sqrt_nonneg _) (hz k)) hf
  simp only [mul_pow,Real.sq_sqrt (hw _),hz1,hy1,Real.sqrt_one,mul_one,add_zero] at HA HB
  have H1:Real.sqrt A+Real.sqrt B≤6*Real.sqrt Δ:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hΔ]
    nlinarith [Real.sq_sqrt hA,Real.sq_sqrt hB,sq_nonneg (Real.sqrt A-Real.sqrt B)]
  have H2:=mul_le_mul_of_nonneg_left H1 (show 0≤2*(j:ℝ)+1 by positivity)
  calc
    _=(∑ i∈S,Real.sqrt (w i.1)*y i.1*z i.2)+(∑ i∈S,y i.1*(Real.sqrt (w i.2)*z i.2)):=by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi=>by ring)
    _≤(2*(j:ℝ)+1)*Real.sqrt A+(2*(j:ℝ)+1)*Real.sqrt B:=add_le_add HA (by simpa only [mul_one] using HB)
    _≤_:=by nlinarith only [H2]

theorem rigidity_higher_sum (m:ℕ) (ξ C h Δ:ℝ) (hξ:0≤ξ) (hξ1:ξ≤1/4) (hC:0≤C)
    (hh:0≤h) (hΔ:0≤Δ) (e term:ℕ→ℝ) (he:∀ j,0≤e j) (heh:∀ j,e j≤h)
    (H:∀ j∈Finset.range m,term (j+2)≤ξ^(j+1)*C*e (j+2)*(2*((j:ℝ)+2)+1)*6*Real.sqrt Δ):
    ∑ j∈Finset.range m,term (j+2)≤60*ξ*C*h*Real.sqrt Δ:=by
  calc
    _≤∑ j∈Finset.range m,ξ^(j+1)*C*e (j+2)*(2*((j:ℝ)+2)+1)*6*Real.sqrt Δ:=Finset.sum_le_sum H
    _≤∑ j∈Finset.range m,((2*((j:ℝ)+2)+1)*ξ^(j+1))*(6*C*h*Real.sqrt Δ):=by
      apply Finset.sum_le_sum
      intro j hj
      have H1:=mul_le_mul_of_nonneg_right (heh (j+2)) (show 0≤ξ^(j+1)*C*(2*((j:ℝ)+2)+1)*6*Real.sqrt Δ by positivity)
      nlinarith only [H1]
    _=(∑ j∈Finset.range m,((2*((j:ℝ)+2)+1)*ξ^(j+1)))*(6*C*h*Real.sqrt Δ):=by rw [Finset.sum_mul]
    _≤_:=by
      have H:=mul_le_mul_of_nonneg_right (rigidity_higher_singles m ξ hξ hξ1) (show 0≤6*C*h*Real.sqrt Δ by positivity)
      nlinarith only [H]

end YangEvenCuts
