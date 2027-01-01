import YangEvenCuts.WickSampleAmplitude
import YangEvenCuts.WickGaussianPolarMoment

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
open MeasureTheory
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s:ℕ}

noncomputable def wickGaussianVectorMoment (g:ι→ℝ) (U:(Fin s→ι)→E) : ℂ :=
  ∑ f:Fin s→ι,∑ h:Fin s→ι,
    (wickRootWeight g f:ℂ)*(wickRootWeight g h:ℂ)*Inner.inner ℂ (U f) (U h)*
      (∏ i:ι,wickGaussianMonomial (wickMultiplicity h i) (wickMultiplicity f i))

theorem wickGaussian_monomial_symm (k l:ℕ) :
    wickGaussianMonomial k l=wickGaussianMonomial l k := by
  rw [wickGaussian_monomial,wickGaussian_monomial]
  by_cases h:k=l
  · subst l; simp
  · simp [h,Ne.symm h]

theorem wickGaussianVectorMoment_match (g:ι→ℝ) (hg:∀ i,0≤g i) (U:(Fin s→ι)→E) :
    wickGaussianVectorMoment g U=(s.factorial:ℂ)*
      (∑ f:Fin s→ι,(wickSampleWeight g f:ℂ)*Inner.inner ℂ (wickSymmetricVector U f) (wickSymmetricVector U f)) := by
  classical
  rw [wickSymmetricVector_matched_moment]
  unfold wickGaussianVectorMoment
  apply Finset.sum_congr rfl
  intro f _
  have hs (h:Fin s→ι) :
      (∏ i:ι,wickGaussianMonomial (wickMultiplicity h i) (wickMultiplicity f i))=
        ∑ e:Equiv.Perm (Fin s),if f∘e=h then (1:ℂ) else 0 := by
    rw [←wickGaussian_product_monomial_sum]
    apply Finset.prod_congr rfl
    intro i _
    exact wickGaussian_monomial_symm _ _
  simp_rw [hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (f∘e)]
  · rw [if_pos rfl,mul_one,wickRootWeight_perm,←pow_two,←Complex.ofReal_pow,wickRootWeight_sq g hg f]
  · intro h _ hne
    simp [Ne.symm hne]
  · simp

theorem wickGaussianVectorMoment_re (g:ι→ℝ) (hg:∀ i,0≤g i) (U:(Fin s→ι)→E) :
    (wickGaussianVectorMoment g U).re=(s.factorial:ℝ)*
      (∑ f:Fin s→ι,wickSampleWeight g f*‖wickSymmetricVector U f‖^2) := by
  rw [wickGaussianVectorMoment_match g hg U]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.re_sum,
    Complex.ofReal_re,Complex.ofReal_im,inner_self_eq_norm_sq_to_K]
  simp [pow_two,Complex.mul_re]

noncomputable def wickGaussianPolynomial (g:ι→ℝ) (U:(Fin s→ι)→E) (x:ι→ℝ×ℝ) : E :=
  ∑ f:Fin s→ι,((wickRootWeight g f:ℂ)*(∏ i:ι,wickPolarPoint (x i)^(wickMultiplicity f i))) • U f

theorem wickGaussianPolynomial_inner (g:ι→ℝ) (U:(Fin s→ι)→E) (x:ι→ℝ×ℝ) :
    (wickPolarJointWeight x:ℂ)*Inner.inner ℂ (wickGaussianPolynomial g U x) (wickGaussianPolynomial g U x)=
      ∑ f:Fin s→ι,∑ h:Fin s→ι,
        ((wickRootWeight g f:ℂ)*(wickRootWeight g h:ℂ)*Inner.inner ℂ (U f) (U h))*
          wickPolarJointMonomial (wickMultiplicity h) (wickMultiplicity f) x := by
  unfold wickGaussianPolynomial
  rw [sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [inner_smul_left,inner_smul_right,wickPolarJointMonomial_factor]
  simp only [map_mul,Complex.conj_ofReal,Complex.star_def]
  ring

theorem wickGaussianPolynomial_integrable (g:ι→ℝ) (U:(Fin s→ι)→E) :
    Integrable (fun x=>(wickPolarJointWeight x:ℂ)*Inner.inner ℂ (wickGaussianPolynomial g U x) (wickGaussianPolynomial g U x))
      (wickPolarJointMeasure ι) := by
  have h:Integrable (fun x=>∑ f:Fin s→ι,∑ h:Fin s→ι,
      ((wickRootWeight g f:ℂ)*(wickRootWeight g h:ℂ)*Inner.inner ℂ (U f) (U h))*
        wickPolarJointMonomial (wickMultiplicity h) (wickMultiplicity f) x) (wickPolarJointMeasure ι):=by
    apply integrable_finsetSum
    intro f _
    apply integrable_finsetSum
    intro h _
    exact (wickPolarJointMonomial_integrable (wickMultiplicity h) (wickMultiplicity f)).const_mul _
  exact h.congr (Filter.Eventually.of_forall (fun x=>(wickGaussianPolynomial_inner g U x).symm))

theorem wickGaussianPolynomial_integral (g:ι→ℝ) (U:(Fin s→ι)→E) :
    (∫ x,(wickPolarJointWeight x:ℂ)*Inner.inner ℂ (wickGaussianPolynomial g U x) (wickGaussianPolynomial g U x)
        ∂wickPolarJointMeasure ι)=wickGaussianVectorMoment g U := by
  simp_rw [wickGaussianPolynomial_inner]
  rw [integral_finsetSum]
  · unfold wickGaussianVectorMoment
    apply Finset.sum_congr rfl
    intro f _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro h _
      rw [integral_const_mul,wickPolarJointMonomial_integral]
    · intro h _
      exact (wickPolarJointMonomial_integrable (wickMultiplicity h) (wickMultiplicity f)).const_mul _
  · intro f _
    apply integrable_finsetSum
    intro h _
    exact (wickPolarJointMonomial_integrable (wickMultiplicity h) (wickMultiplicity f)).const_mul _

theorem wickGaussianPolynomial_norm_integrable (g:ι→ℝ) (U:(Fin s→ι)→E) :
    Integrable (fun x=>wickPolarJointWeight x*‖wickGaussianPolynomial g U x‖^2) (wickPolarJointMeasure ι) := by
  have h:Integrable (fun x=>((wickPolarJointWeight x:ℂ)*Inner.inner ℂ (wickGaussianPolynomial g U x) (wickGaussianPolynomial g U x)).re)
      (wickPolarJointMeasure ι):=(wickGaussianPolynomial_integrable g U).re
  exact h.congr (Filter.Eventually.of_forall (fun x=>by simp [inner_self_eq_norm_sq_to_K,Complex.mul_re,←Complex.ofReal_pow]))

theorem wickGaussianPolynomial_norm_integral (g:ι→ℝ) (hg:∀ i,0≤g i) (U:(Fin s→ι)→E) :
    (∫ x,wickPolarJointWeight x*‖wickGaussianPolynomial g U x‖^2 ∂wickPolarJointMeasure ι)=
      (s.factorial:ℝ)*(∑ f:Fin s→ι,wickSampleWeight g f*‖wickSymmetricVector U f‖^2) := by
  have h:=congrArg Complex.re (wickGaussianPolynomial_integral g U)
  have hRe:=integral_re (wickGaussianPolynomial_integrable g U)
  change (∫ x,((wickPolarJointWeight x:ℂ)*Inner.inner ℂ (wickGaussianPolynomial g U x) (wickGaussianPolynomial g U x)).re ∂wickPolarJointMeasure ι)= (∫ x,(wickPolarJointWeight x:ℂ)*Inner.inner ℂ (wickGaussianPolynomial g U x) (wickGaussianPolynomial g U x) ∂wickPolarJointMeasure ι).re at hRe
  rw [h,wickGaussianVectorMoment_re g hg U] at hRe
  convert hRe using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x=>by simp [inner_self_eq_norm_sq_to_K,Complex.mul_re,←Complex.ofReal_pow])

end
end YangEvenCuts
