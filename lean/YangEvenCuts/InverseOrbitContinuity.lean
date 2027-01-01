import YangEvenCuts.InverseToggleReturn
namespace YangEvenCuts
open scoped InnerProductSpace
set_option maxHeartbeats 500000
variable {d n:ℕ}

theorem inverseBlockTensor_continuous : Continuous (fun x:Reused.Fk (Fin d)=>blockTensor x x):=by
  unfold blockTensor
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro S
  exact (PiLp.continuous_apply 2 _ (blockLeft S)).mul (PiLp.continuous_apply 2 _ (blockRight S))

theorem inverseReturn_continuous (θ:ℝ):Continuous (fun x:Reused.Fk (Fin d)=>majoranaRotationReturn x θ):=by
  let R:=majoranaRotation d θ
  have hc:Continuous (fun x:Reused.Fk (Fin d)=>blockTensor x x):=inverseBlockTensor_continuous
  have hR:Continuous R:=R.continuous_of_finiteDimensional
  exact Complex.continuous_re.comp (hc.inner (hR.comp hc))

theorem inverseOrbit_return_of_generators (f:PlaneFock n) (hf:InverseFixedParity 0 f) (θ:ℝ)
    (hgen:∀ A:EndOp (PlaneFock n),InverseOrbitGenerator n A→∀ x:PlaneFock n,∀ p:ℕ,
      InverseFixedParity p x→majoranaRotationReturn (A x) θ=majoranaRotationReturn x θ)
    (x:PlaneFock n) (hx:x∈inverseOrbit f):
    majoranaRotationReturn x θ=majoranaRotationReturn f θ:=by
  have he:{x|InverseOrbitReachable f x}⊆{x|majoranaRotationReturn x θ=majoranaRotationReturn f θ}:=by
    intro y hy
    change InverseOrbitReachable f y at hy
    change majoranaRotationReturn y θ=majoranaRotationReturn f θ
    induction hy with
    | start=>rfl
    | step A y hA hy ih=>
      have hmem:y∈inverseOrbit f:=subset_closure hy
      rcases inverseOrbit_fixed_parity f y hf hmem with h|h
      · exact (hgen A hA y 0 h).trans ih
      · exact (hgen A hA y 1 h).trans ih
  exact closure_minimal he (isClosed_eq (inverseReturn_continuous θ) continuous_const) hx

end YangEvenCuts
