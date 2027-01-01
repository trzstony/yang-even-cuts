import YangEvenCuts.WickGaussianScalar
import Mathlib.MeasureTheory.Integral.Prod

namespace YangEvenCuts
open Set MeasureTheory Complex
open scoped BigOperators

noncomputable def wickPolarPoint (x:ℝ×ℝ) : ℂ :=
  (Real.sqrt x.1:ℂ)*Complex.exp (Complex.I*(x.2:ℂ))

noncomputable def wickPolarWeight (x:ℝ×ℝ) : ℝ :=
  Real.exp (-x.1)/(2*Real.pi)

noncomputable def wickPolarMeasure : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc 0 (2*Real.pi)))

instance : SigmaFinite wickPolarMeasure := by unfold wickPolarMeasure; infer_instance

theorem wickPolarWeight_nonneg (x:ℝ×ℝ) : 0≤wickPolarWeight x := by unfold wickPolarWeight; positivity

theorem wickPolarMeasure_radius_pos : ∀ᵐ x ∂wickPolarMeasure,0<x.1 := by
  unfold wickPolarMeasure
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact Filter.Eventually.of_forall (fun _=>hr)

theorem wickPolarPoint_norm (x:ℝ×ℝ) : ‖wickPolarPoint x‖=Real.sqrt x.1 := by
  unfold wickPolarPoint
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_exp]
  simp [Complex.mul_re]

theorem wickPolarPoint_norm_sq (x:ℝ×ℝ) (hx:0≤x.1) : ‖wickPolarPoint x‖^2=x.1 := by
  rw [wickPolarPoint_norm,Real.sq_sqrt hx]

theorem wickPolarPoint_monomial (x:ℝ×ℝ) (hx:0≤x.1) (k l:ℕ) :
    wickPolarPoint x^k*star (wickPolarPoint x^l)=
      ((x.1^(((k:ℝ)+l)/2):ℝ):ℂ)*Complex.exp ((((k:ℂ)-(l:ℂ))*Complex.I)*x.2) := by
  unfold wickPolarPoint
  simp only [mul_pow,star_mul,star_pow,Complex.star_def,Complex.conj_ofReal,←Complex.exp_nat_mul,←Complex.exp_conj,
    map_mul,map_natCast,Complex.conj_I]
  have hr:(Real.sqrt x.1:ℂ)^k*(Real.sqrt x.1:ℂ)^l=((x.1^(((k:ℝ)+l)/2):ℝ):ℂ):=by
    rw [←pow_add,←Complex.ofReal_pow,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hx]
    push_cast
    congr 1 <;> ring
  calc
    _ = ((Real.sqrt x.1:ℂ)^k*(Real.sqrt x.1:ℂ)^l)*
      (Complex.exp ((k:ℂ)*(Complex.I*(x.2:ℂ)))*Complex.exp ((l:ℂ)*(-Complex.I*(x.2:ℂ)))):=by ring
    _ = _:=by rw [hr,←Complex.exp_add]; congr 2 <;> ring

end YangEvenCuts
