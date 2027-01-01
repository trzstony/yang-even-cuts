import YangEvenCuts.TransportFourierRepresentation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
namespace YangEvenCuts
open MeasureTheory ProbabilityTheory

noncomputable def transportGaussianMeasure (a b c:ℝ):Measure (ℝ × ℝ):=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p:ℝ × ℝ=>(a*p.1,b*p.1+c*p.2))

instance transportGaussian_probability (a b c:ℝ):IsProbabilityMeasure (transportGaussianMeasure a b c):=by
  unfold transportGaussianMeasure
  constructor
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

theorem transportGaussian_character (a b c:ℝ) (v:ℝ × ℝ):
    (∫ u,transportCharacter u v ∂transportGaussianMeasure a b c)=
      (Real.exp (-((a*v.1+b*v.2)^2+(c*v.2)^2)/2):ℂ):=by
  unfold transportGaussianMeasure
  rw [integral_map (by fun_prop) (transportCharacter_continuous v).aestronglyMeasurable]
  have he:(fun p:ℝ × ℝ=>transportCharacter (a*p.1,b*p.1+c*p.2) v)=
      (fun p:ℝ × ℝ=>Complex.exp (((a*v.1+b*v.2:ℝ):ℂ)*(p.1:ℂ)*Complex.I)*
        Complex.exp (((c*v.2:ℝ):ℂ)*(p.2:ℂ)*Complex.I)):=by
    funext p
    rw [transportCharacter,←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,integral_prod_mul (μ:=gaussianReal 0 1) (ν:=gaussianReal 0 1)
    (fun x:ℝ=>Complex.exp (((a*v.1+b*v.2:ℝ):ℂ)*(x:ℂ)*Complex.I))
    (fun x:ℝ=>Complex.exp (((c*v.2:ℝ):ℂ)*(x:ℂ)*Complex.I))]
  rw [←charFun_apply_real,←charFun_apply_real,charFun_gaussianReal,charFun_gaussianReal]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,NNReal.coe_one,Complex.ofReal_one,one_mul]
  rw [←Complex.exp_add,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem transportGaussian_covariance_character (R S z ρ:ℝ) (hR:0≤R) (hS:0≤S) (hρ:ρ^2≤1)
    (v:ℝ × ℝ):
    let μ:=transportGaussianMeasure (z*Real.sqrt R) (z*ρ*Real.sqrt S) (z*Real.sqrt (1-ρ^2)*Real.sqrt S)
    (∫ u,transportCharacter u v ∂μ)=
      (Real.exp (-z^2*(R*v.1^2+2*ρ*Real.sqrt R*Real.sqrt S*v.1*v.2+S*v.2^2)/2):ℂ):=by
  dsimp only
  rw [transportGaussian_character]
  congr 2
  have hr:=Real.sq_sqrt hR
  have hs:=Real.sq_sqrt hS
  have hc:=Real.sq_sqrt (sub_nonneg.mpr hρ)
  ring_nf
  rw [hr,hs,hc]
  ring
end YangEvenCuts
