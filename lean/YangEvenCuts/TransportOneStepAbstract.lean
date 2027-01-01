import YangEvenCuts.TransportSquareRoot
import YangEvenCuts.TransportPolarIdentities
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem transport_one_step_positive (P:EndOp F) (V:E→ₗ[ℂ] F) (D:EndOp E) (b M:ℝ)
    (hb:0<b) (hM:0≤M)
    (hD:∀ x,b*‖x‖^2≤(Inner.inner ℂ x (D x)).re)
    (hres:∀ x,‖(star P*P) (V x)-V ((D^2) x)‖≤M*‖x‖) (x:E):
    ‖P (V x)-transportPolar P (V (D x))‖≤M/b*‖x‖ := by
  have hh:=transport_square_root_transfer (transportAbs P) D V b M hb hM (transportAbs_nonneg P) hD
    (fun v=>by rw [show transportAbs P^2=star P*P by rw [pow_two,transportAbs_sq]]; exact hres v) x
  have he:P (V x)=transportPolar P (transportAbs P (V x)):=by
    rw [←mul_apply_eq_comp,transport_polar_factor]
  rw [he,←map_sub]
  exact (transportPolar_contract _ _).trans hh

theorem transport_one_step_negative (P:EndOp F) (V:E→ₗ[ℂ] F) (D:EndOp E) (b M:ℝ)
    (hb:0<b) (hM:0≤M)
    (hD:∀ x,b*‖x‖^2≤(Inner.inner ℂ x (D x)).re)
    (hres:∀ x,‖(P*star P) (V x)-V ((D^2) x)‖≤M*‖x‖) (x:E):
    ‖P (star (transportPolar P) (V x))-V (D x)‖≤M/b*‖x‖ := by
  have hh:=transport_square_root_transfer (transportAbs (star P)) D V b M hb hM (transportAbs_nonneg (star P)) hD
    (fun v=>by rw [show transportAbs (star P)^2=P*star P by rw [pow_two,transportAbs_sq,star_star]]; exact hres v) x
  rw [←mul_apply_eq_comp,transport_raise_polar_star]
  exact hh

end
end YangEvenCuts
