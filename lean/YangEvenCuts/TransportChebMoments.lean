import YangEvenCuts.TransportMomentBounds
import YangEvenCuts.TransportCovarianceParams
namespace YangEvenCuts
open MeasureTheory
set_option maxHeartbeats 500000

theorem transportGaussian_three_sq_integrable (a b c:ℝ):
    Integrable (fun p:ℝ×ℝ=>p.1^2) (transportGaussianMeasure a b c) ∧
    Integrable (fun p:ℝ×ℝ=>p.2^2) (transportGaussianMeasure a b c) ∧
    Integrable (fun p:ℝ×ℝ=>(p.1+p.2)^2) (transportGaussianMeasure a b c):=by
  rw [transportGaussianMeasure_map]
  have hm: AEMeasurable (transportTriangular a b c) transportNormalProd:=(transportTriangular a b c).continuous.measurable.aemeasurable
  refine ⟨(integrable_map_measure (by fun_prop) hm).2 ?_,(integrable_map_measure (by fun_prop) hm).2 ?_,
    (integrable_map_measure (by fun_prop) hm).2 ?_⟩
  · exact transportCoord_sq_integrable a b c false
  · exact transportCoord_sq_integrable a b c true
  · have he:(fun p:ℝ×ℝ=>(((transportTriangular a b c) p).1+((transportTriangular a b c) p).2)^2)=
        (fun p=>(transportCoord a (a+b) c true p)^2):=by
      funext p
      simp [transportCoord,transportTriangular]
      ring
    change Integrable (fun p:ℝ×ℝ=>(((transportTriangular a b c) p).1+((transportTriangular a b c) p).2)^2) transportNormalProd
    rw [he]
    exact transportCoord_sq_integrable a (a+b) c true

theorem transportGaussian_three_sq_integrals (a b c:ℝ):
    (∫ p:ℝ×ℝ,p.1^2 ∂transportGaussianMeasure a b c)=a^2 ∧
    (∫ p:ℝ×ℝ,p.2^2 ∂transportGaussianMeasure a b c)=b^2+c^2 ∧
    (∫ p:ℝ×ℝ,(p.1+p.2)^2 ∂transportGaussianMeasure a b c)=(a+b)^2+c^2:=by
  rw [transportGaussianMeasure_map]
  have hm: AEMeasurable (transportTriangular a b c) transportNormalProd:=(transportTriangular a b c).continuous.measurable.aemeasurable
  rw [integral_map hm (by fun_prop),integral_map hm (by fun_prop),integral_map hm (by fun_prop)]
  refine ⟨transportCoord_sq_integral a b c false,transportCoord_sq_integral a b c true,?_⟩
  have he:(fun p:ℝ×ℝ=>(((transportTriangular a b c) p).1+((transportTriangular a b c) p).2)^2)=
      (fun p=>(transportCoord a (a+b) c true p)^2):=by
    funext p
    simp [transportCoord,transportTriangular]
    ring
  rw [he]
  exact transportCoord_sq_integral a (a+b) c true

theorem transport_covariance_three (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t):
    let n:=r+s+t
    let R:=particleR n r
    let S:=particleR n s
    let T:=particleR n t
    let a:=Real.sqrt R
    let b:=transportCorr r s t*Real.sqrt S
    let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
    a^2=R ∧ b^2+c^2=S ∧ (a+b)^2+c^2=T ∧ 0<R ∧ 0<S ∧ 0<T:=by
  dsimp only
  let n:=r+s+t
  let R:=particleR n r
  let S:=particleR n s
  let T:=particleR n t
  let a:=Real.sqrt R
  let b:=transportCorr r s t*Real.sqrt S
  let c:=Real.sqrt (1-transportCorr r s t^2)*Real.sqrt S
  have hR:= (transport_particleR_min hr (by omega:r<n)).1
  have hS:= (transport_particleR_min (by omega:0<s) (by omega:s<n)).1
  have hT:= (transport_particleR_min (by omega:0<t) (by omega:t<n)).1
  have hreq:=transportCovariance_triangular (Real.sqrt R) (Real.sqrt S) (transportCorr r s t)
    (Real.sqrt_pos.2 hR) (Real.sqrt_pos.2 hS) (transportCorr_bound r s t hr hrs hst)
  dsimp only at hreq
  have ha:a^2=R:=Real.sq_sqrt hR.le
  have hb:b^2+c^2=S:=hreq.2.2.2.1.trans (Real.sq_sqrt hS.le)
  have hab:a*b= -(r:ℝ)*s/n:=hreq.2.2.2.2.trans (transportCorr_covariance r s t hr (by omega) (by omega))
  have h3:R+S+2*(-(r:ℝ)*s/n)=T:=by
    obtain ⟨h₁,h₂,h₃⟩:=transport_particleR_formula r s t hr
    change R=_ at h₁
    change S=_ at h₂
    change T=_ at h₃
    rw [h₁,h₂,h₃]
    unfold n
    push_cast
    field_simp
    <;> ring
  exact ⟨ha,hb,by nlinarith only [ha,hb,hab,h3],hR,hS,hT⟩
end YangEvenCuts
