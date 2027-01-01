import YangEvenCuts.TransportGridHeat
import YangEvenCuts.TransportHeatContinuity
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
section
variable {n:ℕ}
theorem transportGrid_heat_continuous (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (hm₁:0≤m₁) (hm₂:0≤m₂) (a d g:ℝ):
    Continuous (transportGridHeatIntegral w x y z b c e m₁ m₂ a d g):=by
  classical
  let H:=transportGridCoeffInterp w x y z b c e m₁ m₂
  let v:=transportGridArg w b c e
  have hex (p:TransportGridIndex n):∃ A:NNReal,∀ l j,‖transportGridCoeff (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ p l j‖≤(A:ℝ):=
    transportGridCoeff_bound w x y z b c e m₁ m₂ hm₁ hm₂ p
  choose A hA using hex
  have hb (i:TransportGridIndex n) (p:ℝ×ℝ):‖H i p‖≤(A i:ℝ):=
    transportInterp2_bounds m₁ m₂ _ _ (A i).coe_nonneg (hA i) p.1 p.2
  have hl (i:TransportGridIndex n):LipschitzWith (4*A i) (H i):=
    transportInterp2_lipschitzWith m₁ m₂ _ (A i) (hA i)
  have he:transportGridHeatIntegral w x y z b c e m₁ m₂ a d g=transportFiniteHeatIntegral H v a d g:=by
    funext t
    unfold transportGridHeatIntegral transportFiniteHeatIntegral
    simp_rw [transportGridFiniteObservable]
    rfl
  rw [he]
  exact transport_finite_heat_continuous H v (fun i=>4*A i) hl (fun i=>(A i:ℝ)) hb a d g

theorem transportGrid_heat_zero (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (hm₁:0≤m₁) (hm₂:0≤m₂) (a d g:ℝ):
    transportGridHeatIntegral w x y z b c e m₁ m₂ a d g 0=
      transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ 0 0 (fun _=>1):=by
  have hr₁:0≤(m₁:ℝ):=by exact_mod_cast hm₁
  have hr₂:0≤(m₂:ℝ):=by exact_mod_cast hm₂
  unfold transportGridHeatIntegral
  have he:(transportHeatSymbol (a^2) (d^2+g^2) (a*d) 0)=(fun _=>1):=by funext p; simp [transportHeatSymbol]
  rw [he]
  simp only [zero_smul,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  unfold transportGridInterpolant transportInterp2 transportInterp1
  simp only [Prod.fst_zero,Prod.snd_zero,transportClamp_eq m₁ 0 (by linarith) hr₁,
    transportClamp_eq m₂ 0 (by linarith) hr₂]
  rw [show (0:ℝ)=((0:ℤ):ℝ) by norm_num,transportLerp_floor,transportLerp_floor]
end
end YangEvenCuts
