import YangEvenCuts.WickGaussianPolar
import Mathlib.MeasureTheory.Integral.Pi

namespace YangEvenCuts
open Set MeasureTheory Complex
open scoped BigOperators

noncomputable def wickPolarRadial (k l:ℕ) (r:ℝ) : ℂ :=
  ((Real.exp (-r)*r^(((k:ℝ)+l)/2):ℝ):ℂ)

noncomputable def wickPolarAngular (k l:ℕ) (t:ℝ) : ℂ :=
  ((2*Real.pi:ℝ):ℂ)⁻¹ * Complex.exp ((((k:ℂ)-(l:ℂ))*Complex.I)*t)

noncomputable def wickPolarMonomial (k l:ℕ) (x:ℝ×ℝ) : ℂ :=
  (wickPolarWeight x:ℂ)*wickPolarPoint x^k*star (wickPolarPoint x^l)

theorem wickPolarRadial_integrable (k l:ℕ) :
    Integrable (wickPolarRadial k l) (volume.restrict (Ioi (0:ℝ))) := by
  have he:0<((k:ℝ)+l)/2+1:=by positivity
  have h:=Real.GammaIntegral_convergent he
  rw [add_sub_cancel_right] at h
  exact h.ofReal

theorem wickPolarAngular_integrable (k l:ℕ) :
    Integrable (wickPolarAngular k l) (volume.restrict (Ioc 0 (2*Real.pi))) := by
  have h:Continuous (wickPolarAngular k l):=by unfold wickPolarAngular; fun_prop
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : 0≤2*Real.pi)).mp (h.intervalIntegrable 0 (2*Real.pi))

theorem wickPolarMonomial_ae (k l:ℕ) :
    wickPolarMonomial k l =ᵐ[wickPolarMeasure] (fun x=>wickPolarRadial k l x.1*wickPolarAngular k l x.2) := by
  filter_upwards [wickPolarMeasure_radius_pos] with x hx
  unfold wickPolarMonomial wickPolarRadial wickPolarAngular wickPolarWeight
  rw [mul_assoc,wickPolarPoint_monomial x hx.le]
  push_cast
  ring

theorem wickPolarMonomial_integrable (k l:ℕ) : Integrable (wickPolarMonomial k l) wickPolarMeasure :=
  ((wickPolarRadial_integrable k l).mul_prod (wickPolarAngular_integrable k l)).congr (wickPolarMonomial_ae k l).symm

theorem wickPolarRadial_integral (k l:ℕ) :
    (∫ r,wickPolarRadial k l r ∂volume.restrict (Ioi (0:ℝ)))=
      (((∫ r:ℝ in Ioi (0:ℝ),Real.exp (-r)*r^(((k:ℝ)+l)/2)):ℝ):ℂ) := by
  unfold wickPolarRadial
  exact integral_complex_ofReal

theorem wickPolarAngular_integral (k l:ℕ) :
    (∫ t,wickPolarAngular k l t ∂volume.restrict (Ioc 0 (2*Real.pi)))=
      wickGaussianAngular ((k:ℤ)-(l:ℤ)) := by
  unfold wickPolarAngular wickGaussianAngular
  rw [integral_const_mul,intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi)]
  push_cast
  rfl

theorem wickPolarMonomial_integral (k l:ℕ) :
    (∫ x,wickPolarMonomial k l x ∂wickPolarMeasure)=wickGaussianMonomial k l := by
  rw [integral_congr_ae (wickPolarMonomial_ae k l)]
  unfold wickPolarMeasure
  rw [integral_prod_mul,wickPolarRadial_integral,wickPolarAngular_integral]
  rfl

section
variable {ι:Type*} [Fintype ι]

noncomputable def wickPolarJointMeasure (ι:Type*) [Fintype ι] : Measure (ι→ℝ×ℝ) :=
  Measure.pi (fun _ :ι=>wickPolarMeasure)

noncomputable def wickPolarJointWeight (x:ι→ℝ×ℝ) : ℝ := ∏ i,wickPolarWeight (x i)

theorem wickPolarJointWeight_nonneg (x:ι→ℝ×ℝ) : 0≤wickPolarJointWeight x :=
  Finset.prod_nonneg (fun i _=>wickPolarWeight_nonneg (x i))

noncomputable def wickPolarJointMonomial (k l:ι→ℕ) (x:ι→ℝ×ℝ) : ℂ :=
  ∏ i,wickPolarMonomial (k i) (l i) (x i)

theorem wickPolarJointMonomial_integrable (k l:ι→ℕ) :
    Integrable (wickPolarJointMonomial k l) (wickPolarJointMeasure ι) :=
  Integrable.fintype_prod (fun i=>wickPolarMonomial_integrable (k i) (l i))

theorem wickPolarJointMonomial_integral (k l:ι→ℕ) :
    (∫ x,wickPolarJointMonomial k l x ∂wickPolarJointMeasure ι)=∏ i,wickGaussianMonomial (k i) (l i) := by
  unfold wickPolarJointMonomial wickPolarJointMeasure
  rw [integral_fintype_prod_eq_prod]
  simp only [wickPolarMonomial_integral]

theorem wickPolarJointMonomial_factor (k l:ι→ℕ) (x:ι→ℝ×ℝ) :
    wickPolarJointMonomial k l x=(wickPolarJointWeight x:ℂ)*
      (∏ i,wickPolarPoint (x i)^(k i))*star (∏ i,wickPolarPoint (x i)^(l i)) := by
  unfold wickPolarJointMonomial wickPolarMonomial wickPolarJointWeight
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Complex.ofReal_prod,star_prod]

end
end YangEvenCuts
