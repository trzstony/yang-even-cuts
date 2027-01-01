import YangEvenCuts.TransportGridRayExpectation
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 250000
theorem transportGridHeatError_ray_formula {n:ℕ} (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (a d g t:ℝ):
    let f:=transportHeatSymbol (a^2) (d^2+g^2) (a*d) t
    let E:=fun (k:Bool) (h:TransportSymbol)=>transportGridRayError w x y z b c e m₁ m₂ h a d g t k
    transportGridHeatError w x y z b c e m₁ m₂ a d g t =
      (∫ p,transportCoord a d g false p • E false f p ∂transportNormalProd)+
      (∫ p,transportCoord a d g true p • E true f p ∂transportNormalProd)-
      t • (a^2 • (∫ p,E false (fun q=>(q.1:ℂ)*f q) p ∂transportNormalProd)+
        (a*d) • (∫ p,E true (fun q=>(q.1:ℂ)*f q) p ∂transportNormalProd)+
        (a*d) • (∫ p,E false (fun q=>(q.2:ℂ)*f q) p ∂transportNormalProd)+
        (d^2+g^2) • (∫ p,E true (fun q=>(q.2:ℂ)*f q) p ∂transportNormalProd)):=by
  rfl
end YangEvenCuts
