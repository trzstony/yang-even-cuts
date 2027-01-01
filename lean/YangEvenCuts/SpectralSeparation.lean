import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! §4 separated spectral blocks.  Instead of a decaying matrix integral,
the inverse commutator bound is proved using a largest singular vector.
This avoids any dimension factor and is equivalent to the estimate in
the paper, with the same constant 1/(a-b). -/
namespace YangEvenCuts
open scoped InnerProductSpace BigOperators

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

local notation "⟪" x ", " y "⟫" => Inner.inner ℂ x y

theorem singular_peak [Nontrivial E] (X : E →ₗ[ℂ] F) :
    ∃ v : E, ‖v‖=1 ∧ X.adjoint (X v) = (‖X v‖^2 : ℝ) • v ∧
      ∀ x : E, ‖X x‖ ≤ ‖X v‖ * ‖x‖ := by
  let P : E →ₗ[ℂ] E := X.adjoint.comp X
  have hP : P.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self X
  let n := Module.finrank ℂ E
  have hn : 0 < n := Module.finrank_pos
  let i₀ : Fin n := ⟨0,hn⟩
  let b := hP.eigenvectorBasis (show Module.finrank ℂ E = n from rfl)
  let lam := hP.eigenvalues (show Module.finrank ℂ E = n from rfl)
  let v := b i₀
  have hv : ‖v‖=1 := b.orthonormal.norm_eq_one _
  have hev : P v = (lam i₀ : ℂ) • v := hP.apply_eigenvectorBasis rfl i₀
  have hre (x : E) : (⟪x,P x⟫).re = ‖X x‖^2 := by
    change (⟪x,X.adjoint (X x)⟫).re = _
    rw [LinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (X x)
  have hlam : lam i₀ = ‖X v‖^2 := by
    have h := hre v
    rw [hev,inner_smul_right] at h
    have hv' : (⟪v,v⟫) = 1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
    rw [hv',mul_one,Complex.ofReal_re] at h
    exact h
  refine ⟨v,hv,?_,?_⟩
  · rw [← hlam]
    exact hev
  · intro x
    have hdiag (i : Fin n) : b.repr (P x) i = (lam i : ℂ) * b.repr x i :=
      hP.eigenvectorBasis_apply_self_apply rfl x i
    have he : ⟪x,P x⟫ = ∑ i, (lam i : ℂ) * (‖b.repr x i‖^2 : ℝ) := by
      rw [← b.repr.inner_map_map,PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [hdiag]
      simp only [RCLike.inner_apply,starRingEnd_apply]
      rw [show (lam i : ℂ) * b.repr x i * star (b.repr x i) =
        (lam i : ℂ) * (b.repr x i * star (b.repr x i)) by ring]
      simp [Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]
    have hh := congrArg Complex.re he
    rw [hre] at hh
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero] at hh
    have hbound : ‖X x‖^2 ≤ lam i₀ * ‖x‖^2 := by
      rw [hh,← b.repr.norm_map x,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hP.eigenvalues_antitone rfl (show i₀ ≤ i from Nat.zero_le _)) (sq_nonneg _)
    rw [hlam,← mul_pow] at hbound
    exact le_of_sq_le_sq hbound (by positivity)

/-- Quantitative inverse of the separated commutator, in pointwise
operator norm form. The hypotheses say A≥aI and B≤bI as quadratic forms.
No dimension occurs in the conclusion. -/
theorem separated_sylvester_bound [Nontrivial E]
    (A : F →ₗ[ℂ] F) (B : E →ₗ[ℂ] E) (X : E →ₗ[ℂ] F)
    (a b M : ℝ) (hab : b < a) (hM : 0 ≤ M)
    (hA : ∀ u : F, a * ‖u‖^2 ≤ (⟪u,A u⟫).re)
    (hB : ∀ v : E, (⟪v,B v⟫).re ≤ b * ‖v‖^2)
    (hres : ∀ v : E, ‖A (X v) - X (B v)‖ ≤ M * ‖v‖) :
    ∀ v : E, ‖X v‖ ≤ (M/(a-b)) * ‖v‖ := by
  obtain ⟨v,hv,he,hmax⟩ := singular_peak X
  have htop : ‖X v‖ ≤ M/(a-b) := by
    by_cases hzero : ‖X v‖ = 0
    · rw [hzero]; positivity
    have hn : 0 < ‖X v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have h₁ : (⟪X v,X (B v)⟫).re ≤ b * ‖X v‖^2 := by
      rw [← LinearMap.adjoint_inner_left,he]
      change (⟪((‖X v‖^2 : ℝ) : ℂ) • v, B v⟫).re ≤ _
      rw [inner_smul_left]
      simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have hh := hB v
      rw [hv,one_pow,mul_one] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖X v‖)]
    have h₂ : (⟪X v,A (X v) - X (B v)⟫).re ≤ ‖X v‖ * M := by
      have hnorm := norm_inner_le_norm (𝕜:=ℂ) (X v) (A (X v) - X (B v))
      have hreal := Complex.re_le_norm (⟪X v,A (X v) - X (B v)⟫)
      have h := hres v
      rw [hv,mul_one] at h
      exact hreal.trans (hnorm.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
    rw [inner_sub_right,Complex.sub_re] at h₂
    have h₃ : (a-b)*‖X v‖^2 ≤ ‖X v‖*M := by linarith [hA (X v)]
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    apply le_of_mul_le_mul_right _ hn
    nlinarith [h₃]
  intro x
  exact (hmax x).trans (mul_le_mul_of_nonneg_right htop (norm_nonneg _))

#print axioms singular_peak
#print axioms separated_sylvester_bound
end
end YangEvenCuts
