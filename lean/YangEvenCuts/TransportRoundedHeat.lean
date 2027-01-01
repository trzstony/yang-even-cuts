import YangEvenCuts.TransportPaperHeat
import YangEvenCuts.TransportRoundedBadTail
namespace YangEvenCuts
open MeasureTheory
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem transport_heat_rounded_expectation (w:Form (2*n) 2) (x y z:PlaneFock n) (r s t:ℕ)
    (m₁ m₂:ℤ) (hm₁:0≤m₁) (hm₂:0≤m₂) (a b c:ℝ):
    transportGridHeatIntegral w x y z r s t m₁ m₂ a b c 1=
    ∑ p∈transportRoundBox m₁ m₂,(transportRoundedMass (transportGaussianMeasure a b c) m₁ m₂ p.1 p.2:ℂ)*
      transportGrid (b:=r) (c:=s) (e:=t) w x y z m₁ m₂ p.1 p.2 (transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1):=by
  let f:=transportHeatSymbol (a^2) (b^2+c^2) (a*b) 1
  let F:=fun l j=>transportGrid (b:=r) (c:=s) (e:=t) w x y z m₁ m₂ l j f
  let interp:=fun p:ℝ×ℝ=>transportInterp2 m₁ m₂ F p.1 p.2
  have hmeas:Measurable interp:=by
    unfold interp
    simp_rw [transportInterp2_round_sum m₁ m₂ hm₁ hm₂]
    exact Finset.measurable_sum _ (fun l _=>Finset.measurable_sum _ (fun j _=>
      (Complex.continuous_ofReal.measurable.comp (((transportRoundWeight_measurable m₁ l).comp measurable_fst).mul
        ((transportRoundWeight_measurable m₂ j).comp measurable_snd))).mul_const _))
  have hh:transportGridHeatIntegral w x y z r s t m₁ m₂ a b c 1=
    ∫ p,interp p ∂transportGaussianMeasure a b c:=by
    unfold transportGridHeatIntegral transportGaussianMeasure
    rw [integral_map (by fun_prop) hmeas.aestronglyMeasurable]
    simp only [one_smul]
    rfl
  rw [hh,transportRoundBox,Finset.sum_product]
  exact transportRoundedMass_expectation (transportGaussianMeasure a b c) m₁ m₂ hm₁ hm₂ F
end YangEvenCuts
