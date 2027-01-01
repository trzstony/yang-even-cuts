import YangEvenCuts.WickGaussianNormMoment

namespace YangEvenCuts
open scoped BigOperators
open MeasureTheory
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s:ℕ}

/-- The manuscript's symmetrized word moment, under the pointwise
normalized Gaussian-combination word bound. The pointwise bound is
instantiated for actual Wick preceding letters separately. -/
theorem wickFamily_symmetric_bound (g:ι→ℝ) (lam:ℝ) (hlam:0≤lam) (hg:∀ i,0≤g i)
    (hs:∑ i,g i=1) (hgLam:∀ i,g i≤lam) (hs0:0<s) (U:(Fin s→ι)→E)
    (hpoint:∀ x:ι→ℝ×ℝ,‖wickGaussianPolynomial g U x‖^2≤wickGaussianR g x^s) :
    (∑ f:Fin s→ι,wickSampleWeight g f*‖wickSymmetricVector U f‖^2)≤
      (Real.exp 1*(lam+1/(s:ℝ)))^s := by
  have h:=integral_mono (wickGaussianPolynomial_norm_integrable g U) (wickGaussianR_integrable g s)
    (fun x=>mul_le_mul_of_nonneg_left (hpoint x) (wickPolarJointWeight_nonneg x))
  rw [wickGaussianPolynomial_norm_integral g hg U,wickGaussianR_integral] at h
  have hf:0<(s.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos s
  have hh:(∑ f:Fin s→ι,wickSampleWeight g f*‖wickSymmetricVector U f‖^2)≤wickFamilyMoment g s/(s.factorial:ℝ):=
    (le_div_iff₀ hf).mpr (by rw [mul_comm]; exact h)
  exact hh.trans (wickFamilyMoment_factorial g lam hlam hg hs hgLam hs0)

end
end YangEvenCuts
