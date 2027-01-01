import YangEvenCuts.TransportSteinCorrelated
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory

theorem transportGaussianMeasure_map (a b c:ℝ):
    transportGaussianMeasure a b c=transportNormalProd.map (transportTriangular a b c):=by
  unfold transportGaussianMeasure transportNormalProd
  congr 1

theorem transport_stein_covariance (F:ℝ×ℝ→ℂ) (K:NNReal) (hF:LipschitzWith K F)
    (A:ℝ) (hA:0≤A) (hbF:∀ p,‖F p‖≤A) (a b c:ℝ) (ha:a≠0) (hc:c≠0):
    let μ:=transportGaussianMeasure a b c
    let D₁:=∫ p,deriv (fun x=>F (x,p.2)) p.1 ∂μ
    let D₂:=∫ p,deriv (fun y=>F (p.1,y)) p.2 ∂μ
    (∫ p,p.1 • F p ∂μ)=a^2 • D₁+(a*b) • D₂ ∧
    (∫ p,p.2 • F p ∂μ)=(a*b) • D₁+(b^2+c^2) • D₂:=by
  dsimp only
  rw [transportGaussianMeasure_map]
  let T:=transportTriangular a b c
  have hmeas:Measurable T:=T.continuous.measurable
  have hm₁:Measurable (fun p:ℝ×ℝ=>deriv (fun x=>F (x,p.2)) p.1):=by
    have hm:=measurable_deriv_with_param (f:=fun y x:ℝ=>F (x,y))
      (by change Continuous (fun p:ℝ×ℝ=>F (p.2,p.1)); exact hF.continuous.comp (continuous_snd.prodMk continuous_fst))
    exact hm.comp (measurable_snd.prodMk measurable_fst)
  have hm₂:Measurable (fun p:ℝ×ℝ=>deriv (fun y=>F (p.1,y)) p.2):=
    measurable_deriv_with_param (f:=fun y x:ℝ=>F (y,x)) hF.continuous
  rw [integral_map (μ:=transportNormalProd) (φ:=transportTriangular a b c) (f:=fun p=>p.1 • F p) hmeas.aemeasurable (continuous_fst.smul hF.continuous).aestronglyMeasurable,
      integral_map (μ:=transportNormalProd) (φ:=transportTriangular a b c) (f:=fun p=>p.2 • F p) hmeas.aemeasurable (continuous_snd.smul hF.continuous).aestronglyMeasurable,
      integral_map (μ:=transportNormalProd) (φ:=transportTriangular a b c) hmeas.aemeasurable hm₁.aestronglyMeasurable,integral_map (μ:=transportNormalProd) (φ:=transportTriangular a b c) hmeas.aemeasurable hm₂.aestronglyMeasurable]
  have hae:=transportTriangular_ae_diff F K hF a b c ha hc
  have he₁:(fun p=>deriv (fun x=>F (x,(T p).2)) (T p).1)=ᵐ[transportNormalProd]
      (fun p=>fderiv ℝ F (T p) (1,0)):=by
    filter_upwards [hae] with p hp
    exact transport_fderiv_first F (T p) hp
  have he₂:(fun p=>deriv (fun y=>F ((T p).1,y)) (T p).2)=ᵐ[transportNormalProd]
      (fun p=>fderiv ℝ F (T p) (0,1)):=by
    filter_upwards [hae] with p hp
    exact transport_fderiv_second F (T p) hp
  rw [integral_congr_ae he₁,integral_congr_ae he₂]
  exact transport_stein_triangular F K hF A hA hbF a b c ha hc
end YangEvenCuts
