import YangEvenCuts.SpectralSeparation

/-! Iterated inversion on separated bands and the sum version of the
Sylvester estimate, as used for D[D,T]+[D,T]D. -/
namespace YangEvenCuts
open scoped InnerProductSpace

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [Nontrivial E]

noncomputable def sylvester (A : F →ₗ[ℂ] F) (B : E →ₗ[ℂ] E)
    (X : E →ₗ[ℂ] F) : E →ₗ[ℂ] F := A.comp X-X.comp B

theorem separated_sylvester_iterate (A : F →ₗ[ℂ] F) (B : E →ₗ[ℂ] E)
    (X : E →ₗ[ℂ] F) (a b M : ℝ) (hab : b<a) (hM : 0≤M)
    (hA : ∀ u : F, a * ‖u‖^2 ≤ (Inner.inner ℂ u (A u)).re)
    (hB : ∀ v : E, (Inner.inner ℂ v (B v)).re ≤ b * ‖v‖^2)
    (h : ℕ) (hres : ∀ v : E, ‖((sylvester A B)^[h] X) v‖ ≤ M*‖v‖) :
    ∀ v : E, ‖X v‖ ≤ M/(a-b)^h*‖v‖ := by
  induction h generalizing X with
  | zero => simpa using hres
  | succ h ih =>
    have h' : ∀ v : E, ‖((sylvester A B)^[h] (sylvester A B X)) v‖ ≤ M*‖v‖ := by
      simpa only [Function.iterate_succ_apply] using hres
    have hbound := ih (sylvester A B X) h'
    have hh := separated_sylvester_bound A B X a b (M/(a-b)^h) hab (by positivity) hA hB
      (by simpa [sylvester] using hbound)
    simpa [pow_succ,div_div] using hh

theorem sum_sylvester_bound (A : F →ₗ[ℂ] F) (B : E →ₗ[ℂ] E)
    (X : E →ₗ[ℂ] F) (a b M : ℝ) (hab : 0 < a+b) (hM : 0≤M)
    (hA : ∀ u : F, a * ‖u‖^2 ≤ (Inner.inner ℂ u (A u)).re)
    (hB : ∀ v : E, b * ‖v‖^2 ≤ (Inner.inner ℂ v (B v)).re)
    (hres : ∀ v : E, ‖A (X v) + X (B v)‖ ≤ M*‖v‖) :
    ∀ v : E, ‖X v‖ ≤ M/(a+b)*‖v‖ := by
  have hb : -b<a := by linarith
  have hBn (v : E) : (Inner.inner ℂ v ((-B) v)).re ≤ -b*‖v‖^2 := by
    simp only [LinearMap.neg_apply,inner_neg_right,Complex.neg_re,neg_mul]
    exact neg_le_neg (hB v)
  have hh := separated_sylvester_bound A (-B) X a (-b) M hb hM hA hBn
    (by simpa [sub_eq_add_neg] using hres)
  simpa using hh

#print axioms separated_sylvester_iterate
#print axioms sum_sylvester_bound
end
end YangEvenCuts
