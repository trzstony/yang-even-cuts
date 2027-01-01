import YangEvenCuts.WickGaussianVectorMoment

namespace YangEvenCuts
open scoped BigOperators
open MeasureTheory
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {s:ℕ}

noncomputable def wickGaussianR (g:ι→ℝ) (x:ι→ℝ×ℝ) : ℝ :=
  ∑ i,g i*‖wickPolarPoint (x i)‖^2

theorem wickGaussianR_nonneg (g:ι→ℝ) (hg:∀ i,0≤g i) (x:ι→ℝ×ℝ) :
    0≤wickGaussianR g x:=Finset.sum_nonneg (fun i _=>mul_nonneg (hg i) (sq_nonneg _))

theorem wickGaussianR_pow (g:ι→ℝ) (x:ι→ℝ×ℝ) (s:ℕ) :
    ((wickPolarJointWeight x*wickGaussianR g x^s:ℝ):ℂ)=
      ∑ f:Fin s→ι,(wickSampleWeight g f:ℂ)*wickPolarJointMonomial (wickMultiplicity f) (wickMultiplicity f) x := by
  unfold wickGaussianR
  rw [Fintype.sum_pow,Finset.mul_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Complex.ofReal_mul,Finset.prod_mul_distrib,wickSampleWeight,wickSample_product_multiplicity
    (fun i=>‖wickPolarPoint (x i)‖^2),wickPolarJointMonomial_factor]
  push_cast
  have h: (∏ i:ι,(‖wickPolarPoint (x i)‖:ℂ)^(2*wickMultiplicity f i))=
      (∏ i:ι,wickPolarPoint (x i)^wickMultiplicity f i)*
      star (∏ i:ι,wickPolarPoint (x i)^wickMultiplicity f i):=by
    rw [star_prod,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_mul,star_pow,←mul_pow,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp_rw [←pow_mul]
  rw [h]
  ring

theorem wickGaussianR_integrable (g:ι→ℝ) (s:ℕ) :
    Integrable (fun x=>wickPolarJointWeight x*wickGaussianR g x^s) (wickPolarJointMeasure ι) := by
  have h:Integrable (fun x=>∑ f:Fin s→ι,(wickSampleWeight g f:ℂ)*wickPolarJointMonomial (wickMultiplicity f) (wickMultiplicity f) x)
      (wickPolarJointMeasure ι):=by
    apply integrable_finsetSum
    intro f _
    exact (wickPolarJointMonomial_integrable (wickMultiplicity f) (wickMultiplicity f)).const_mul _
  have h' := h.congr (Filter.Eventually.of_forall (fun x=>(wickGaussianR_pow g x s).symm))
  exact h'.re.congr (Filter.Eventually.of_forall (fun x=>Complex.ofReal_re _))

theorem wickGaussianR_integral (g:ι→ℝ) (s:ℕ) :
    (∫ x,wickPolarJointWeight x*wickGaussianR g x^s ∂wickPolarJointMeasure ι)=wickFamilyMoment g s := by
  have hh:(∫ x,((wickPolarJointWeight x*wickGaussianR g x^s:ℝ):ℂ) ∂wickPolarJointMeasure ι)=
      (wickFamilyMoment g s:ℂ):=by
    simp_rw [wickGaussianR_pow]
    rw [integral_finsetSum]
    · unfold wickFamilyMoment wickMomentTerm wickSampleWeight
      push_cast
      apply Finset.sum_congr rfl
      intro f _
      rw [integral_const_mul,wickPolarJointMonomial_integral]
      simp [wickGaussian_monomial]
    · intro f _
      exact (wickPolarJointMonomial_integrable (wickMultiplicity f) (wickMultiplicity f)).const_mul _
  rw [integral_complex_ofReal] at hh
  exact_mod_cast hh

end
end YangEvenCuts
