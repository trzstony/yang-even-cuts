import YangEvenCuts.WickTestTail
import YangEvenCuts.WickInitialExp
import YangEvenCuts.WickFiniteConvolution
import YangEvenCuts.ConjugationResidual

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section Scalar
variable {ι:Type*} [Fintype ι]

theorem weighted_shifted_positive_rms (p v:ι→ℝ) (hp:∀ i,0≤p i)
    (hn:∑ i,p i=1) (c D:ℝ) (hc:0≤c) (hD:0≤D) (hv:∀ i,0≤v i)
    (h:∑ i,p i*(max (v i-c) 0)^2≤D^2) :
    ∑ i,p i*(v i)^2≤(c+D)^2 := by
  let a:=fun i=>max (v i-c) 0
  have ha:∀ i,0≤a i:=fun i=>le_max_right _ _
  have hfirst:=weighted_sum_square Finset.univ p a (fun i _=>hp i)
  rw [hn,one_mul] at hfirst
  have hsum:∑ i,p i*a i≤D:=le_of_sq_le_sq (hfirst.trans h) hD
  have hpoint (i:ι):v i≤c+a i:=by dsimp [a]; linarith [le_max_left (v i-c) 0]
  calc
    _ ≤ ∑ i,p i*(c+a i)^2:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hv i) (hpoint i) 2) (hp i)
    _ = c^2+2*c*(∑ i,p i*a i)+(∑ i,p i*(a i)^2):=by
      simp_rw [add_sq,mul_add]
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,hn,one_mul,Finset.mul_sum]
      congr 1
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsum (show 0≤2*c by positivity)]

end Scalar
section General
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem gramD_spectral_norm_sq (A:EndOp E) (x:E) :
    ‖gramD A x‖^2=∑ i,spectralWeights A x i*(spectralRate A i)^2 := by
  unfold gramD
  rw [spectralDiag_norm_sq,spectralDiag_quadratic]
  apply Finset.sum_congr rfl
  intro i _
  unfold spectralWeights spectralRate
  ring

theorem gramD_test_rms (A:EndOp E) (x:E) (hx:‖x‖=1) (α L c:ℝ) (hα:0<α) (hL:1≤L) (hc:0≤c)
    (h:‖(((Real.exp (-α*c):ℝ):ℂ) • expGram A α) x‖≤Real.exp L) :
    ‖gramD A x‖≤c+4*L/α := by
  let p:=spectralWeights A x
  let v:=spectralRate A
  have hp:∀ i,0≤p i:=fun i=>sq_nonneg _
  have hn:∑ i,p i=1:=spectralWeights_sum A x hx
  have hs:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [centered_expGram_norm_sq,←Real.exp_nat_mul] at hs
  norm_num at hs
  have hh:=positive_second_of_expTest p (fun i=>v i-c) hp hn α L hα hL hs
  have hD:0≤4*L/α:=by positivity
  have hm:(2*L/α)^2+2/α^2≤(4*L/α)^2:=by
    apply (le_of_mul_le_mul_right _ (pow_pos hα 2))
    field_simp
    nlinarith
  have hh':∑ i,p i*(max (v i-c) 0)^2≤(4*L/α)^2:=hh.trans hm
  have hrms:=weighted_shifted_positive_rms p v hp hn c (4*L/α) hc hD (fun i=>Real.sqrt_nonneg _) hh'
  apply le_of_sq_le_sq _ (by positivity)
  rw [gramD_spectral_norm_sq]
  exact hrms

theorem gramD_letter_rms (A:EndOp E) (x:E) (hx:‖x‖=1) (α L c:ℝ) (hα:0<α) (hL:1≤L) (hc:0≤c)
    (hJ:∀ y,‖alJ A y‖≤‖y‖)
    (h:‖(((Real.exp (-α*c):ℝ):ℂ) • expGram A α) x‖≤Real.exp L) :
    ‖A x‖≤c+4*L/α ∧ ‖star A x‖≤c+4*L/α := by
  have hD:=gramD_test_rms A x hx α L c hα hL hc h
  have h₁:‖A x‖≤‖gramD A x‖:=by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [gramD_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂:‖star A x‖≤‖gramD A x‖:=by
    have hh:=hJ x
    have hi:=norm_inner_le_norm (𝕜:=ℂ) x (alJ A x)
    have hq:((Inner.inner ℂ x (alJ A x))).re=‖star A x‖^2-‖A x‖^2:=by
      have h₁ : (Inner.inner ℂ x (alN A x)).re = ‖A x‖^2 := by
        rw [alN,mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
        exact inner_self_eq_norm_sq (𝕜:=ℂ) _
      have h₂ : (Inner.inner ℂ x ((A*star A) x)).re = ‖(star A) x‖^2 := by
        rw [mul_apply_eq_comp]
        have hh := LinearMap.adjoint_inner_right (star A) x ((star A) x)
        rw [show Inner.inner ℂ x (A ((star A) x))=Inner.inner ℂ ((star A) x) ((star A) x) by
          simpa only [←LinearMap.star_eq_adjoint,star_star] using hh]
        exact inner_self_eq_norm_sq (𝕜:=ℂ) _
      unfold alJ opComm
      rw [LinearMap.sub_apply,inner_sub_right,Complex.sub_re,h₂]
      exact congrArg (fun t:ℝ=>‖star A x‖^2-t) h₁
    have hq' := (Complex.re_le_norm _).trans (hi.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
    rw [hq] at hq'
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [gramD_norm_sq,pow_two]
    linarith
  exact ⟨h₁.trans hD,h₂.trans hD⟩

end General
end YangEvenCuts
