import YangEvenCuts.TransportHeatCancel
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 500000
theorem transport_heat_one_derivative (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hA:0≤A) (hb:∀ p,‖F p‖≤A) (a b c z:ℝ) (ha:a≠0) (hc:c≠0) (hz:z≠0)
    (v:ℝ×ℝ):
    let T:=transportTriangular a b c
    let heat:=transportHeatSymbol (a^2) (b^2+c^2) (a*b)
    let D₁:=∫ p,transportRayError F v (T p) z false ∂transportNormalProd
    let D₂:=∫ p,transportRayError F v (T p) z true ∂transportNormalProd
    HasDerivAt (fun t=>(∫ p,F (t • T p) ∂transportNormalProd)*heat t v)
      (((∫ p,(T p).1 • transportRayError F v (T p) z false ∂transportNormalProd)+
        (∫ p,(T p).2 • transportRayError F v (T p) z true ∂transportNormalProd)-
        z • ((a^2*v.1+a*b*v.2) • D₁+(a*b*v.1+(b^2+c^2)*v.2) • D₂))*heat z v) z:=by
  dsimp only
  let T:=transportTriangular a b c
  let heat:=transportHeatSymbol (a^2) (b^2+c^2) (a*b)
  have h:= (transport_ray_integral_hasDeriv F K hF A hb a b c z ha hc hz).mul
    (transportHeatSymbol_hasDeriv (a^2) (b^2+c^2) (a*b) z v)
  let M:=∫ p,F (z • T p) ∂transportNormalProd
  let D₁:=∫ p,fderiv ℝ F (z • T p) (1,0) ∂transportNormalProd
  let D₂:=∫ p,fderiv ℝ F (z • T p) (0,1) ∂transportNormalProd
  let X₁:=∫ p,(T p).1 • F (z • T p) ∂transportNormalProd
  let X₂:=∫ p,(T p).2 • F (z • T p) ∂transportNormalProd
  let Q₁:=∫ p,(T p).1 • fderiv ℝ F (z • T p) (1,0) ∂transportNormalProd
  let Q₂:=∫ p,(T p).2 • fderiv ℝ F (z • T p) (0,1) ∂transportNormalProd
  have hQ:(∫ p,fderiv ℝ F (z • T p) (T p) ∂transportNormalProd)=Q₁+Q₂:=by
    have he:(fun p=>fderiv ℝ F (z • T p) (T p))=(fun p=>(T p).1 • fderiv ℝ F (z • T p) (1,0)+
        (T p).2 • fderiv ℝ F (z • T p) (0,1)):=by funext p; exact transport_fderiv_decomp F _ _ _
    rw [he]
    exact integral_add (transport_ray_weighted_fderiv_integrable F K hF a b c z false false)
      (transport_ray_weighted_fderiv_integrable F K hF a b c z true true)
  have hE₁: (∫ p,transportRayError F v (T p) z false ∂transportNormalProd)=D₁+v.1 • M:=
    transport_ray_error_integral F K hF A hb a b c z v false
  have hE₂: (∫ p,transportRayError F v (T p) z true ∂transportNormalProd)=D₂+v.2 • M:=
    transport_ray_error_integral F K hF A hb a b c z v true
  have hW₁: (∫ p,(T p).1 • transportRayError F v (T p) z false ∂transportNormalProd)=Q₁+v.1 • X₁:=
    transport_ray_error_weighted_integral F K hF A hb a b c z v false
  have hW₂: (∫ p,(T p).2 • transportRayError F v (T p) z true ∂transportNormalProd)=Q₂+v.2 • X₂:=
    transport_ray_error_weighted_integral F K hF A hb a b c z v true
  have ⟨hs₁,hs₂⟩:=transport_scaled_stein F K hF A hA hb a b c z ha hc hz
  have hcanc:=transport_heat_cancel_scalar a b c z v.1 v.2 M D₁ D₂ X₁ X₂ Q₁ Q₂ hs₁ hs₂
  change HasDerivAt (fun t=>(∫ p,F (t • T p) ∂transportNormalProd)*heat t v) _ z
  change HasDerivAt (fun t=>(∫ p,F (t • T p) ∂transportNormalProd)*heat t v)
    ((∫ p,fderiv ℝ F (z • T p) (T p) ∂transportNormalProd)*heat z v+
      M*(((-z*transportCovQuadratic (a^2) (b^2+c^2) (a*b) v:ℝ):ℂ)*heat z v)) z at h
  rw [hQ] at h
  rw [hE₁,hE₂,hW₁,hW₂,←hcanc]
  convert h using 1
  simp only [Complex.real_smul]
  push_cast
  ring
end YangEvenCuts
