import YangEvenCuts.TransportGridCoeff
import YangEvenCuts.TransportGridAnalytic
import YangEvenCuts.TransportFiniteHeat
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
section
variable {n:ℕ}
noncomputable def transportGridCoeffInterp (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (p:TransportGridIndex n) (X:ℝ×ℝ):ℂ:=
  transportInterp2 m₁ m₂ (transportGridCoeff (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ p) X.1 X.2

attribute [local irreducible] transportGridCoeff transportGridArg transportGrid transportVolumeCoeff transportVolumeArg transportGridError

theorem transportGridFiniteObservable (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (f:TransportSymbol) (X:ℝ×ℝ):
    transportGridInterpolant w x y z b c e m₁ m₂ f X=
      transportFiniteObservable (transportGridCoeffInterp w x y z b c e m₁ m₂)
      (transportGridArg w b c e) f X:=by
  exact transportGridInterpolant_sum w x y z b c e m₁ m₂ f X

theorem transportGridFiniteError (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (f:TransportSymbol) (X:ℝ×ℝ) (k:Bool):
    transportGridError w x y z b c e m₁ m₂
      (fun u=>if k then (u.2:ℂ) else (u.1:ℂ)) f X.1 X.2 k=
      transportFiniteError (transportGridCoeffInterp w x y z b c e m₁ m₂)
        (transportGridArg w b c e) f X k:=by
  unfold transportGridError transportFiniteError
  dsimp only
  have h₁:(fun u=>transportInterp2 m₁ m₂ (fun i j=>transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ i j f) u X.2)=
    (fun u=>transportFiniteObservable (transportGridCoeffInterp w x y z b c e m₁ m₂) (transportGridArg w b c e) f (u,X.2)):=by
    funext u
    exact transportGridFiniteObservable w x y z b c e m₁ m₂ f (u,X.2)
  have h₂:(fun u=>transportInterp2 m₁ m₂ (fun i j=>transportGrid (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ i j f) X.1 u)=
    (fun u=>transportFiniteObservable (transportGridCoeffInterp w x y z b c e m₁ m₂) (transportGridArg w b c e) f (X.1,u)):=by
    funext u
    exact transportGridFiniteObservable w x y z b c e m₁ m₂ f (X.1,u)
  rw [h₁,h₂]
  congr 1
  exact transportGridFiniteObservable w x y z b c e m₁ m₂ (fun u=>(if k then (u.2:ℂ) else (u.1:ℂ))*f u) X

noncomputable def transportGridHeatIntegral (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (a d g t:ℝ):ℂ:=
  ∫ p,transportGridInterpolant w x y z b c e m₁ m₂ (transportHeatSymbol (a^2) (d^2+g^2) (a*d) t)
    (t • transportTriangular a d g p) ∂transportNormalProd

noncomputable def transportGridHeatError (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (a d g t:ℝ):ℂ:=
  let T:=transportTriangular a d g
  let f:=transportHeatSymbol (a^2) (d^2+g^2) (a*d) t
  let E:=fun k h p=>transportGridError w x y z b c e m₁ m₂
    (fun u=>if k then (u.2:ℂ) else (u.1:ℂ)) h (t • T p).1 (t • T p).2 k
  let f₁:=fun u:ℝ×ℝ=>(u.1:ℂ)*f u
  let f₂:=fun u:ℝ×ℝ=>(u.2:ℂ)*f u
  (∫ p,(T p).1 • E false f p ∂transportNormalProd)+
  (∫ p,(T p).2 • E true f p ∂transportNormalProd)-
  t • (a^2 • (∫ p,E false f₁ p ∂transportNormalProd)+(a*d) • (∫ p,E true f₁ p ∂transportNormalProd)+
    (a*d) • (∫ p,E false f₂ p ∂transportNormalProd)+(d^2+g^2) • (∫ p,E true f₂ p ∂transportNormalProd))

theorem transportGrid_heat_derivative (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (hm₁:0≤m₁) (hm₂:0≤m₂)
    (a d g t:ℝ) (ha:a≠0) (hg:g≠0) (ht:t≠0):
    HasDerivAt (transportGridHeatIntegral w x y z b c e m₁ m₂ a d g)
      (transportGridHeatError w x y z b c e m₁ m₂ a d g t) t:=by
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
    funext t'
    unfold transportGridHeatIntegral transportFiniteHeatIntegral
    simp_rw [transportGridFiniteObservable]
    rfl
  have he':transportGridHeatError w x y z b c e m₁ m₂ a d g t=transportFiniteHeatError H v a d g t:=by
    unfold transportGridHeatError transportFiniteHeatError
    dsimp only
    simp_rw [transportGridFiniteError]
    have hh (f:TransportSymbol) (P:ℝ×ℝ):transportGridError w x y z b c e m₁ m₂
        (fun u=>(u.2:ℂ)) f P.1 P.2 true=transportFiniteError H v f P true:=by
      simpa only [if_true] using transportGridFiniteError w x y z b c e m₁ m₂ f P true
    simp only [if_true]
    simp_rw [hh]
    rfl
  rw [he,he']
  exact transport_finite_heat_derivative H v (fun i=>4*A i) hl (fun i=>(A i:ℝ)) (fun i=>(A i).coe_nonneg) hb a d g t ha hg ht
end
end YangEvenCuts
