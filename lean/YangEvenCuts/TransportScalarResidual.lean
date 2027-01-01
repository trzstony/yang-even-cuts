import YangEvenCuts.TransportOneStepAbstract
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
 [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem transport_residual_change_factor (B:EndOp E) (F₀:EndOp F) (V:E→ₗ[ℂ] F)
    (a c2 e eps:ℝ) (he:0≤e) (heps:0≤eps)
    (hV:∀ z,‖V z‖≤‖z‖) (x:E)
    (hx:‖B x-x‖≤eps*‖x‖)
    (hr:‖F₀ (V x)-V (B x)-(a:ℂ) • V x‖≤e*‖x‖) :
    ‖F₀ (V x)-V ((c2:ℂ) • B x)‖≤(e+|1-c2| * eps+|1-c2+a|)*‖x‖ := by
  let z:=F₀ (V x)-V (B x)-(a:ℂ) • V x
  have h:F₀ (V x)-V ((c2:ℂ) • B x)=z+V (((1-c2:ℝ):ℂ) • (B x-x))+((1-c2+a:ℝ):ℂ) • V x:=by
    simp only [z,map_smul,map_sub,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add,sub_smul,add_smul,one_smul,smul_sub]
    abel
  rw [h]
  have h₁:‖V (((1-c2:ℝ):ℂ) • (B x-x))‖≤|1-c2| * eps*‖x‖:=by
    calc
      _≤‖((1-c2:ℝ):ℂ) • (B x-x)‖:=hV _
      _=|1-c2| *‖B x-x‖:=by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      _≤_:=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h₂:‖((1-c2+a:ℝ):ℂ) • V x‖≤|1-c2+a| *‖x‖:=by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hV _) (abs_nonneg _)
  calc
    _≤‖z+V (((1-c2:ℝ):ℂ) • (B x-x))‖+‖((1-c2+a:ℝ):ℂ) • V x‖:=norm_add_le _ _
    _≤(‖z‖+‖V (((1-c2:ℝ):ℂ) • (B x-x))‖)+‖((1-c2+a:ℝ):ℂ) • V x‖:=add_le_add_left (norm_add_le _ _) _
    _≤_:=by change ‖z‖≤e*‖x‖ at hr; linarith only [hr,h₁,h₂]

end
end YangEvenCuts
