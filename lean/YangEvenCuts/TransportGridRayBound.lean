import YangEvenCuts.TransportGridErrorAll
import YangEvenCuts.TransportGridHeat
import YangEvenCuts.TransportGaussianTailMoments
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
section
variable {n:ℕ}
noncomputable def transportGridRayError (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (f:TransportSymbol) (a d g t:ℝ) (k:Bool) (p:ℝ×ℝ):ℂ:=
  transportGridError w x y z b c e m₁ m₂ (fun u=>if k then (u.2:ℂ) else (u.1:ℂ))
    f (t • transportTriangular a d g p).1 (t • transportTriangular a d g p).2 k

attribute [local irreducible] transportGridCoeff transportGrid transportGridError transportGridCoeffInterp
theorem transportGridRayError_measurable (w:Form (2*n) 2) (x y z:PlaneFock n)
    (b c e:ℕ) (m₁ m₂:ℤ) (hm₁:0≤m₁) (hm₂:0≤m₂) (f:TransportSymbol)
    (a d g t:ℝ) (ha:a≠0) (hg:g≠0) (ht:t≠0) (k:Bool):
    AEStronglyMeasurable (transportGridRayError w x y z b c e m₁ m₂ f a d g t k) transportNormalProd:=by
  classical
  let H:=transportGridCoeffInterp w x y z b c e m₁ m₂
  let v:=transportGridArg w b c e
  have hex (p:TransportGridIndex n):∃ A:NNReal,∀ l j,‖transportGridCoeff (b:=b) (c:=c) (e:=e) w x y z m₁ m₂ p l j‖≤(A:ℝ):=
    transportGridCoeff_bound w x y z b c e m₁ m₂ hm₁ hm₂ p
  choose A hA using hex
  have hb (i:TransportGridIndex n) (p:ℝ×ℝ):‖H i p‖≤(A i:ℝ):=by
    unfold H transportGridCoeffInterp
    exact transportInterp2_bounds m₁ m₂ _ _ (A i).coe_nonneg (hA i) p.1 p.2
  have hl (i:TransportGridIndex n):LipschitzWith (4*A i) (H i):=by
    unfold H transportGridCoeffInterp
    exact transportInterp2_lipschitzWith m₁ m₂ _ (A i) (hA i)
  have hae:=transportFinite_error_ae H v f (fun i=>4*A i) hl a d g t ha hg ht k
  have he:transportGridRayError w x y z b c e m₁ m₂ f a d g t k=
    (fun p=>transportFiniteError H v f (t • transportTriangular a d g p) k):=by
    funext p
    exact transportGridFiniteError w x y z b c e m₁ m₂ f (t • transportTriangular a d g p) k
  rw [he]
  have hsum:Integrable (fun p=>∑ i,transportRayError (H i) (v i) (transportTriangular a d g p) t k*f (v i)) transportNormalProd:=
    integrable_finsetSum Finset.univ (fun i _=>(transport_ray_error_integrable (H i) (4*A i) (hl i) (A i)
      (hb i) a d g t (v i) k).mul_const (f (v i)))
  exact hsum.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hae)

variable {b c e:ℕ} {m₁ m₂:ℤ} {W₁ W₂ W₃ eps ρmax:ℝ}

theorem transportGridRay_error_ae (w:Form (2*n) 2) (x y z:PlaneFock n)
    (H:TransportGridData w x y z b c e m₁ m₂ W₁ W₂ W₃ eps ρmax)
    (u v ρ a d g t K:ℝ) (hu:0<u) (hv:0<v) (he:0<eps) (hρ:|ρ|≤1/2)
    (ha:a≠0) (hg:g≠0) (ht:0<t) (i j:ℕ) (hij:i+j≤1) (k:Bool)
    (hm:K*Real.sqrt (transportVariance a d g k:ℝ)≤(if k then (m₂:ℝ) else (m₁:ℝ))):
    let L₁:=transportMinL eps u
    let L₂:=transportMinL eps v
    let L:=if k then L₂ else L₁
    let M:=transportGaussianCost^2*L₁^i*L₂^j
    let B:=transportBaseErr ρmax (if k then W₂ else W₁) W₃ (if k then particleR n c else particleR n b) (particleR n e) eps L
    let s:=transportTailSet a d g t K k
    ∀ᵐ p ∂transportNormalProd,
      ‖transportGridRayError w x y z b c e m₁ m₂ (transportGaussianWeighted u v ρ i j) a d g t k p‖≤
        M*(B+ρmax*L*(s.indicator (fun _=>1) p)):=by
  dsimp only
  let T:=transportTriangular a d g
  let L₁:=transportMinL eps u
  let L₂:=transportMinL eps v
  let M:=transportGaussianCost^2*L₁^i*L₂^j
  have hM:0≤M:=by unfold M; positivity [transportMinL_nonneg eps u he hu,transportMinL_nonneg eps v he hv]
  filter_upwards [transport_gaussian_coordinate_no_integer a d g t ha hg ht.ne'] with p hp
  cases k
  · have hb:=transportGrid_error_all_first w x y z H u v ρ (t • T p).1 (t • T p).2 he hu hv hρ i j hij hp.1
    have hc:((if (m₁:ℝ)≤|(t • T p).1| then 1 else 0):ℝ)≤(transportTailSet a d g t K false).indicator (fun _=>1) p:=by
      by_cases h:(m₁:ℝ)≤|(t • T p).1|
      · have hs:p∈transportTailSet a d g t K false:=by
          change K*Real.sqrt (transportVariance a d g false:ℝ)≤|t*transportCoord a d g false p|
          exact hm.trans h
        rw [if_pos h,Set.indicator_of_mem hs]
      · rw [if_neg h]
        exact Set.indicator_nonneg (fun _ _=>zero_le_one) _
    change ‖_‖≤M*(transportBaseErr ρmax W₁ W₃ (particleR n b) (particleR n e) eps L₁+ρmax*L₁*_) at hb
    change ‖_‖≤M*(transportBaseErr ρmax W₁ W₃ (particleR n b) (particleR n e) eps L₁+ρmax*L₁*_)
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hc (mul_nonneg H.hρ (transportMinL_nonneg eps u he hu)))) hM)
  · have hb:=transportGrid_error_all_second w x y z H u v ρ (t • T p).1 (t • T p).2 he hu hv hρ i j hij hp.2
    have hc:((if (m₂:ℝ)≤|(t • T p).2| then 1 else 0):ℝ)≤(transportTailSet a d g t K true).indicator (fun _=>1) p:=by
      by_cases h:(m₂:ℝ)≤|(t • T p).2|
      · have hs:p∈transportTailSet a d g t K true:=by
          change K*Real.sqrt (transportVariance a d g true:ℝ)≤|t*transportCoord a d g true p|
          exact hm.trans h
        rw [if_pos h,Set.indicator_of_mem hs]
      · rw [if_neg h]
        exact Set.indicator_nonneg (fun _ _=>zero_le_one) _
    change ‖_‖≤M*(transportBaseErr ρmax W₂ W₃ (particleR n c) (particleR n e) eps L₂+ρmax*L₂*_) at hb
    change ‖_‖≤M*(transportBaseErr ρmax W₂ W₃ (particleR n c) (particleR n e) eps L₂+ρmax*L₂*_)
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hc (mul_nonneg H.hρ (transportMinL_nonneg eps v he hv)))) hM)
end
end YangEvenCuts
