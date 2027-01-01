import YangEvenCuts.TransportGaussianDensityLaw
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory
set_option maxHeartbeats 400000

theorem transportGaussianDensity_formula (a b c x y:ℝ) (ha:0<a) (hc:0<c):
    transportGaussianDensity a b c (x,y)=ENNReal.ofReal
      (Real.exp (-((x/a)^2+((y-b*x/a)/c)^2)/2)/(2*Real.pi*a*c)):=by
  let A:NNReal:=⟨a^2,sq_nonneg _⟩
  let C:NNReal:=⟨c^2,sq_nonneg _⟩
  change gaussianPDF 0 A x*gaussianPDF (b*x/a) C y=_
  rw [gaussianPDF_def,gaussianPDF_def,←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  change (gaussianPDFReal 0 A x)*gaussianPDFReal (b*x/a) C y=_
  unfold gaussianPDFReal
  change (Real.sqrt (2*Real.pi*a^2))⁻¹*Real.exp (-(x-0)^2/(2*a^2))*
    ((Real.sqrt (2*Real.pi*c^2))⁻¹*Real.exp (-(y-b*x/a)^2/(2*c^2)))=_
  rw [Real.sqrt_mul (by positivity) (a^2),Real.sqrt_mul (by positivity) (c^2),Real.sqrt_sq ha.le,Real.sqrt_sq hc.le,sub_zero]
  have he:-(x^2)/(2*a^2)+(-(y-b*x/a)^2/(2*c^2))= -((x/a)^2+((y-b*x/a)/c)^2)/2:=by field_simp; ring
  have hnorm:(Real.sqrt (2*Real.pi)*a)*(Real.sqrt (2*Real.pi)*c)=2*Real.pi*a*c:=by
    calc
      _=(Real.sqrt (2*Real.pi))^2*a*c:=by ring
      _=_:=by rw [Real.sq_sqrt (by positivity)]
  calc
    _=((Real.sqrt (2*Real.pi)*a)*(Real.sqrt (2*Real.pi)*c))⁻¹*
      (Real.exp (-x^2/(2*a^2))*Real.exp (-(y-b*x/a)^2/(2*c^2))):=by rw [mul_inv_rev]; ring
    _=_:=by rw [hnorm,←Real.exp_add,he]; ring

theorem transportGaussian_centered_law (r s t a b c:ℝ) (hr:0<r) (hs:0 < s) (ht:0 < t)
    (ha:0<a) (hc:0<c)
    (hR:a^2=r*(s+t)/(r+s+t)) (hS:b^2+c^2=s*(r+t)/(r+s+t))
    (hC:a*b= -r*s/(r+s+t)):
    transportGaussianMeasure a b c=(volume:Measure (ℝ×ℝ)).withDensity
      (fun p=>ENNReal.ofReal (transportCenteredDensity r s t p.1 p.2)):=by
  rw [transportGaussian_density_law a b c ha.ne' hc.ne']
  congr 1
  funext p
  rw [transportGaussianDensity_formula a b c p.1 p.2 ha hc,
    transport_covariance_density_match r s t a b c p.1 p.2 hr hs ht ha hc hR hS hC]

theorem transportCenteredDensity_continuous (r s t:ℝ):
    Continuous (fun p:ℝ×ℝ=>transportCenteredDensity r s t p.1 p.2):=by
  unfold transportCenteredDensity transportCenteredQuadratic
  fun_prop

theorem transportCenteredDensity_nonneg (r s t x y:ℝ) (hr:0≤r) (hs:0≤s) (ht:0≤t):
    0≤transportCenteredDensity r s t x y:=by unfold transportCenteredDensity; positivity
end YangEvenCuts
