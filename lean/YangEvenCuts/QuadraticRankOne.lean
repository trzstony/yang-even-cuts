import YangEvenCuts.ReusedHilbertFock

/-! The quantitative noncommutative contradiction at the end of Lemma 4.2.
Only the commutator errors on the *unit image vectors* are used, never
multiplication by possibly unbounded operator norms. -/
namespace YangEvenCuts
open scoped InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

local notation "⟪" x ", " y "⟫" => Inner.inner ℂ x y

theorem rankOne_commutator_identity (A B : E →ₗ[ℂ] E) (x : E)
    (hAB : A * B = B * A) :
    ⟪(star A) (B x), (star A) (B x)⟫ =
      ⟪(star A) (A x), (star B) (B x)⟫ +
      ⟪A x, ((star B * A - A * star B) (B x))⟫ +
      ⟪B x, ((A * star A - star A * A) (B x))⟫ := by
  have he : A (B x) = B (A x) := by
    exact congrArg (fun T : E →ₗ[ℂ] E => T x) hAB
  have h₁ : ⟪(star A) (B x), (star A) (B x)⟫ =
      ⟪B x, A ((star A) (B x))⟫ := by
    have h := LinearMap.adjoint_inner_right (star A) (B x) ((star A) (B x))
    simpa only [← LinearMap.star_eq_adjoint,star_star] using h.symm
  have h₂ : ⟪A (B x), A (B x)⟫ = ⟪B x, (star A) (A (B x))⟫ := by
    rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
  have h₃ : ⟪A (B x), A (B x)⟫ = ⟪A x, (star B) (A (B x))⟫ := by
    rw [he, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
  have h₄ : ⟪(star A) (A x), (star B) (B x)⟫ = ⟪A x, A ((star B) (B x))⟫ := by
    rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,inner_sub_right]
  rw [h₁,h₄,← h₂,← h₃]
  ring

/-- A dimension-free version of the contradiction in the last paragraph
of Lemma 4.2.  Numerical constant 1/10 is merely a convenient threshold. -/
theorem rankOne_two_images_impossible (A B : E →ₗ[ℂ] E) (x : E) (ε : ℝ)
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/10)
    (hx : ‖x‖ = 1) (ha : ‖A x‖ = 1) (hb : ‖B x‖ = 1)
    (hAB : A * B = B * A)
    (haa : ‖(star A) (A x) - x‖ ≤ ε)
    (hbb : ‖(star B) (B x) - x‖ ≤ ε)
    (hab : ‖(star A) (B x)‖ ≤ ε)
    (hc₁ : ‖(star B * A - A * star B) (B x)‖ ≤ ε)
    (hc₂ : ‖(A * star A - star A * A) (B x)‖ ≤ ε) : False := by
  let a := (star A) (A x) - x
  let b := (star B) (B x) - x
  have ha' : (star A) (A x) = x + a := by simp [a]
  have hb' : (star B) (B x) = x + b := by simp [b]
  have hnormₐ : ‖a‖ ≤ ε := haa
  have hnorm_b : ‖b‖ ≤ ε := hbb
  have negpart (u v : E) : -(‖u‖ * ‖v‖) ≤ (⟪u,v⟫).re := by
    have hr := Complex.abs_re_le_norm (⟪u,v⟫)
    have hn := norm_inner_le_norm u v (𝕜 := ℂ)
    exact (neg_le_neg hn).trans (neg_le_of_abs_le hr)
  have h₁ := negpart x b
  have h₂ := negpart a x
  have h₃ := negpart a b
  have h₄ := negpart (A x) ((star B * A - A * star B) (B x))
  have h₅ := negpart (B x) ((A * star A - star A * A) (B x))
  rw [hx,one_mul] at h₁
  rw [hx,mul_one] at h₂
  rw [ha,one_mul] at h₄
  rw [hb,one_mul] at h₅
  have hprod : ‖a‖ * ‖b‖ ≤ ε * ε :=
    mul_le_mul hnormₐ hnorm_b (norm_nonneg _) hε
  have h := congrArg Complex.re (rankOne_commutator_identity A B x hAB)
  rw [ha',hb',inner_add_left,inner_add_right,inner_add_right] at h
  have hre (v : E) : (⟪v,v⟫).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  simp only [Complex.add_re,hre,hx,one_pow] at h
  have hsq : ‖(star A) (B x)‖^2 ≤ ε^2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
  have hεsq : ε^2 ≤ (1/10 : ℝ)^2 := pow_le_pow_left₀ hε hsmall 2
  nlinarith only [h,h₁,h₂,h₃,h₄,h₅,hnormₐ,hnorm_b,hprod,hc₁,hc₂,hsq,hεsq,hsmall]

#print axioms rankOne_commutator_identity
#print axioms rankOne_two_images_impossible
end
end YangEvenCuts
