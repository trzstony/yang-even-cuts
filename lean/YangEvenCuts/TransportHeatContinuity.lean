import YangEvenCuts.TransportFiniteHeat
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
set_option maxHeartbeats 500000
theorem transport_ray_integral_lipschitz (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hb:∀ p,‖F p‖≤A) (a b c:ℝ):
    let T:=transportTriangular a b c
    let M:=∫ p,‖T p‖ ∂transportNormalProd
    LipschitzWith (Real.toNNReal ((K:ℝ)*M)) (fun t:ℝ=>∫ p,F (t • T p) ∂transportNormalProd):=by
  dsimp only
  let T:=transportTriangular a b c
  let M:=∫ p,‖T p‖ ∂transportNormalProd
  have hM:0≤M:=integral_nonneg (fun _=>norm_nonneg _)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,←integral_sub (transport_ray_value_integrable F K hF A hb a b c u)
      (transport_ray_value_integrable F K hF A hb a b c v)]
  change ‖∫ p,F (u • T p)-F (v • T p) ∂transportNormalProd‖≤((K:ℝ)*M).toNNReal*dist u v
  rw [Real.coe_toNNReal _ (mul_nonneg K.coe_nonneg hM),dist_eq_norm]
  calc
    _≤∫ p,‖F (u • T p)-F (v • T p)‖ ∂transportNormalProd:=norm_integral_le_integral_norm _
    _≤∫ p,((K:ℝ)*‖u-v‖)*‖T p‖ ∂transportNormalProd:=by
      apply integral_mono ((transport_ray_value_integrable F K hF A hb a b c u).sub
        (transport_ray_value_integrable F K hF A hb a b c v)).norm
        ((transportTriangular_norm_integrable a b c).const_mul _)
      intro p
      have hh:=hF.dist_le_mul (u • T p) (v • T p)
      rw [dist_eq_norm,dist_eq_norm,←sub_smul,norm_smul] at hh
      exact hh.trans_eq (by ring)
    _=_:=by rw [integral_const_mul]; unfold M; ring

section
variable {ι:Type*} [Fintype ι]
theorem transport_finite_heat_continuous (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ)
    (K:ι→NNReal) (h:∀ i,LipschitzWith (K i) (H i)) (A:ι→ℝ)
    (hb:∀ i p,‖H i p‖≤A i) (a b c:ℝ):
    Continuous (transportFiniteHeatIntegral H v a b c):=by
  have he:transportFiniteHeatIntegral H v a b c=(fun t=>∑ i,(∫ p,H i (t • transportTriangular a b c p) ∂transportNormalProd)*
      transportHeatSymbol (a^2) (b^2+c^2) (a*b) t (v i)):=by
    funext t
    exact transportFinite_integral H v _ K h A hb a b c t
  rw [he]
  apply continuous_finsetSum
  intro i _
  exact (transport_ray_integral_lipschitz (H i) (K i) (h i) (A i) (hb i) a b c).continuous.mul
    (by unfold transportHeatSymbol; fun_prop)

theorem transport_finite_heat_zero (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (a b c:ℝ):
    transportFiniteHeatIntegral H v a b c 0=transportFiniteObservable H v (fun _=>1) 0:=by
  unfold transportFiniteHeatIntegral
  have he:(transportHeatSymbol (a^2) (b^2+c^2) (a*b) 0)=(fun _=>1):=by
    funext p
    simp [transportHeatSymbol]
  rw [he]
  simp [measureReal_def]
end
end YangEvenCuts
