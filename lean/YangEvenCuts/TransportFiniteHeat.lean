import YangEvenCuts.TransportFiniteIntegrals
import YangEvenCuts.TransportHeatOne
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
set_option maxHeartbeats 800000
section
variable {ι:Type*} [Fintype ι]
noncomputable def transportFiniteHeatIntegral (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (a b c z:ℝ):ℂ:=
  ∫ p,transportFiniteObservable H v (transportHeatSymbol (a^2) (b^2+c^2) (a*b) z)
    (z • transportTriangular a b c p) ∂transportNormalProd

noncomputable def transportFiniteHeatError (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ) (a b c z:ℝ):ℂ:=
  let T:=transportTriangular a b c
  let f:=transportHeatSymbol (a^2) (b^2+c^2) (a*b) z
  let E:=fun k g=>∫ p,transportFiniteError H v g (z • T p) k ∂transportNormalProd
  let f₁:=fun u:ℝ×ℝ=>(u.1:ℂ)*f u
  let f₂:=fun u:ℝ×ℝ=>(u.2:ℂ)*f u
  (∫ p,(T p).1 • transportFiniteError H v f (z • T p) false ∂transportNormalProd)+
  (∫ p,(T p).2 • transportFiniteError H v f (z • T p) true ∂transportNormalProd)-
  z • (a^2 • E false f₁+(a*b) • E true f₁+(a*b) • E false f₂+(b^2+c^2) • E true f₂)

theorem transport_finite_heat_derivative (H:ι→ℝ×ℝ→ℂ) (v:ι→ℝ×ℝ)
    (K:ι→NNReal) (h:∀ i,LipschitzWith (K i) (H i)) (A:ι→ℝ) (hA:∀ i,0≤A i)
    (hb:∀ i p,‖H i p‖≤A i) (a b c z:ℝ) (ha:a≠0) (hc:c≠0) (hz:z≠0):
    HasDerivAt (transportFiniteHeatIntegral H v a b c) (transportFiniteHeatError H v a b c z) z:=by
  let T:=transportTriangular a b c
  let heat:=transportHeatSymbol (a^2) (b^2+c^2) (a*b)
  let D:=fun i k=>∫ p,transportRayError (H i) (v i) (T p) z k ∂transportNormalProd
  let W:=fun i k=>∫ p,(if k then (T p).2 else (T p).1) • transportRayError (H i) (v i) (T p) z k ∂transportNormalProd
  have he:transportFiniteHeatIntegral H v a b c=(fun t=>∑ i,(∫ p,H i (t • T p) ∂transportNormalProd)*heat t (v i)):=by
    funext t
    exact transportFinite_integral H v (heat t) K h A hb a b c t
  have hder (i:ι):HasDerivAt (fun t=>(∫ p,H i (t • T p) ∂transportNormalProd)*heat t (v i))
    ((W i false+W i true-z • ((a^2*(v i).1+a*b*(v i).2) • D i false+(a*b*(v i).1+(b^2+c^2)*(v i).2) • D i true))*heat z (v i)) z:=
    transport_heat_one_derivative (H i) (K i) (h i) (A i) (hA i) (hb i) a b c z ha hc hz (v i)
  rw [he]
  have hs:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>hder i)
  convert hs using 1
  unfold transportFiniteHeatError
  dsimp only
  have hW₁:=transportFinite_weighted_error_integral H v (heat z) K h A hb a b c z ha hc hz false
  have hW₂:=transportFinite_weighted_error_integral H v (heat z) K h A hb a b c z ha hc hz true
  have hD₁:=transportFinite_error_integral H v (fun u=> (u.1:ℂ)*heat z u) K h A hb a b c z ha hc hz false
  have hD₂:=transportFinite_error_integral H v (fun u=> (u.1:ℂ)*heat z u) K h A hb a b c z ha hc hz true
  have hD₃:=transportFinite_error_integral H v (fun u=> (u.2:ℂ)*heat z u) K h A hb a b c z ha hc hz false
  have hD₄:=transportFinite_error_integral H v (fun u=> (u.2:ℂ)*heat z u) K h A hb a b c z ha hc hz true
  dsimp only at hW₁ hW₂ hD₁ hD₂ hD₃ hD₄
  simp only [Bool.false_eq_true,if_false,if_true,heat] at hW₁ hW₂ hD₁ hD₂ hD₃ hD₄
  rw [hW₁,hW₂,hD₁,hD₂,hD₃,hD₄]
  simp only [smul_add,Finset.smul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [D,W,T,heat]
  try simp only [Complex.real_smul]
  push_cast
  ring
end
end YangEvenCuts
