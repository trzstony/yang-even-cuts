import YangEvenCuts.TransportGaussianCharacter
import YangEvenCuts.TransportDensityCovariance
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 600000
attribute [local irreducible] gaussianPDF gaussianPDFReal

noncomputable def transportGaussianDensity (a b c:ℝ) (p:ℝ×ℝ):ENNReal:=
  gaussianPDF 0 ⟨a^2,sq_nonneg _⟩ p.1 * gaussianPDF (b*p.1/a) ⟨c^2,sq_nonneg _⟩ p.2

theorem transportGaussianDensity_measurable (a b c:ℝ):Measurable (transportGaussianDensity a b c):=by
  unfold transportGaussianDensity
  apply Measurable.fun_mul
  · exact (measurable_gaussianPDF _ _).comp measurable_fst
  · exact measurable_uncurry_gaussianPDF.comp
      (((measurable_const.mul measurable_fst).div_const a).prodMk (measurable_const.prodMk measurable_snd))

theorem transport_normal_affine (b c:ℝ):
    (gaussianReal 0 1).map (fun y=>b+c*y)=gaussianReal b ⟨c^2,sq_nonneg _⟩:=by
  rw [show (fun y:ℝ=>b+c*y)=(fun z:ℝ=>b+z) ∘ (fun y:ℝ=>c*y) by rfl,
    ←Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,gaussianReal_map_const_add]
  simp only [mul_zero, mul_one, add_zero,zero_add]
  congr 1

theorem transportGaussian_density_law (a b c:ℝ) (ha:a≠0) (hc:c≠0):
    transportGaussianMeasure a b c=(volume:Measure (ℝ×ℝ)).withDensity (transportGaussianDensity a b c):=by
  let A:NNReal:=⟨a^2,sq_nonneg _⟩
  let C:NNReal:=⟨c^2,sq_nonneg _⟩
  have hA:A≠0:=by
    intro h
    have he:=congrArg NNReal.toReal h
    exact pow_ne_zero 2 ha he
  have hC:C≠0:=by
    intro h
    have he:=congrArg NNReal.toReal h
    exact pow_ne_zero 2 hc he
  apply Measure.ext_of_lintegral
  intro f hf
  unfold transportGaussianMeasure
  rw [lintegral_map hf (by fun_prop)]
  rw [lintegral_prod (fun p:ℝ×ℝ=>f (a*p.1,b*p.1+c*p.2)) (hf.comp (by fun_prop)).aemeasurable]
  let F:=fun x:ℝ=>∫⁻ y:ℝ,gaussianPDF (b*x/a) C y*f (x,y)
  have hF:Measurable F:=by
    apply Measurable.lintegral_prod_right
    exact (measurable_uncurry_gaussianPDF.comp
      (((measurable_const.mul measurable_fst).div_const a).prodMk (measurable_const.prodMk measurable_snd))).fun_mul hf
  have hinner (x:ℝ):
      (∫⁻ y:ℝ,f (a*x,b*x+c*y) ∂gaussianReal 0 1)=F (a*x):=by
    rw [←lintegral_map (f:=fun y:ℝ=>f (a*x,y)) (hf.comp (measurable_const.prodMk measurable_id)) (by fun_prop : Measurable (fun y:ℝ=>b*x+c*y)),
      transport_normal_affine (b*x) c]
    change (∫⁻ y:ℝ,f (a*x,y) ∂gaussianReal (b*x) C)=_
    have hfx:Measurable (fun y:ℝ=>f (a*x,y)):=hf.comp (measurable_const.prodMk measurable_id)
    rw [gaussianReal_of_var_ne_zero _ hC,lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfx]
    unfold F
    rw [show b*(a*x)/a=b*x by field_simp]
    rfl
  simp_rw [hinner]
  rw [←lintegral_map hF (by fun_prop : Measurable (fun x:ℝ=>a*x))]
  have hmap:(gaussianReal 0 1).map (fun x=>a*x)=gaussianReal 0 A:=by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero,mul_one]
    congr 1
  rw [hmap,gaussianReal_of_var_ne_zero _ hA,lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hF]
  rw [lintegral_withDensity_eq_lintegral_mul _ (transportGaussianDensity_measurable a b c) hf]
  change (∫⁻ x:ℝ,gaussianPDF 0 A x*F x)=
    ∫⁻ p:ℝ×ℝ,transportGaussianDensity a b c p*f p ∂((volume:Measure ℝ).prod volume)
  rw [lintegral_prod _ ((transportGaussianDensity_measurable a b c).fun_mul hf).aemeasurable]
  apply lintegral_congr
  intro x
  unfold F
  have hy:Measurable (fun y:ℝ=>gaussianPDF (b*x/a) C y*f (x,y)):=
    (measurable_gaussianPDF _ _).fun_mul (hf.comp (measurable_const.prodMk measurable_id))
  rw [←lintegral_const_mul _ hy]
  apply lintegral_congr
  intro y
  unfold transportGaussianDensity
  dsimp only
  rw [mul_assoc]
end YangEvenCuts
