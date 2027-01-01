import YangEvenCuts.WeightedConjugation

/-! Signed quadratic residual of the conjugated letter, using weighted
cross term rather than the (unbounded) unweighted letter norm. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem spectralDiag_norm_sq (A:EndOp E) (f:ℝ→ℝ) (x:E) :
    ‖spectralDiag A f x‖^2=(Inner.inner ℂ x (spectralDiag A (fun z => f z*f z) x)).re := by
  rw [← spectralDiag_mul,mul_apply_eq_comp,← spectralDiag_inner]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

theorem gramDHalf_norm_sq (A:EndOp E) (x:E) :
    ‖gramDHalf A x‖^2=(Inner.inner ℂ x (gramD A x)).re := by
  unfold gramDHalf
  rw [spectralDiag_norm_sq,← spectralDiag_mul,← gramDHalf,gramDHalf_sq]

theorem gramD_norm_sq (A:EndOp E) (x:E) :
    ‖gramD A x‖^2=‖A x‖^2+‖x‖^2 := by
  unfold gramD
  rw [spectralDiag_norm_sq,← spectralDiag_mul,← gramD,gramD_sq,
    LinearMap.add_apply,one_apply_eq_self,inner_add_right,Complex.add_re,
    alN,mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  exact congrArg₂ (·+·) (inner_self_eq_norm_sq (𝕜:=ℂ) (A x)) (inner_self_eq_norm_sq (𝕜:=ℂ) x)

theorem alLetter_sq_error (A:EndOp E) (hJ:∀ x:E,‖alJ A x‖≤‖x‖) (b:Bool) (x:E) :
    |‖alLetter A b x‖^2-‖gramD A x‖^2|≤2*‖x‖^2 := by
  rw [gramD_norm_sq]
  cases b
  · simp only [alLetter,Bool.false_eq_true,ite_false]
    rw [show ‖A x‖^2-(‖A x‖^2+‖x‖^2)= -‖x‖^2 by ring,abs_neg,abs_of_nonneg (sq_nonneg _)]
    linarith [sq_nonneg ‖x‖]
  · have he : (Inner.inner ℂ x (alJ A x)).re=‖star A x‖^2-‖A x‖^2 := by
      have h₁ : (Inner.inner ℂ x (alN A x)).re = ‖A x‖^2 := by
        rw [alN,mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
        exact inner_self_eq_norm_sq (𝕜:=ℂ) _
      have h₂ : (Inner.inner ℂ x ((A*star A) x)).re = ‖(star A) x‖^2 := by
        have h := LinearMap.adjoint_inner_right (star A) x ((star A) x)
        have hh : Inner.inner ℂ x ((A*star A) x) = Inner.inner ℂ ((star A) x) ((star A) x) := by
          simpa only [← LinearMap.star_eq_adjoint,star_star,mul_apply_eq_comp] using h
        rw [hh]
        exact inner_self_eq_norm_sq (𝕜:=ℂ) _
      unfold alJ opComm
      rw [LinearMap.sub_apply,inner_sub_right,Complex.sub_re,h₂]
      exact congrArg (fun a:ℝ => ‖star A x‖^2-a) h₁
    have h : |(Inner.inner ℂ x (alJ A x)).re|≤‖x‖^2 :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm x (alJ A x)).trans
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (hJ x) (norm_nonneg _)))
    rw [he] at h
    simp only [alLetter,ite_true]
    rw [show ‖star A x‖^2-(‖A x‖^2+‖x‖^2)=
      (‖star A x‖^2-‖A x‖^2)-‖x‖^2 by ring]
    have hh := abs_sub_le (‖star A x‖^2-‖A x‖^2) 0 (‖x‖^2)
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg ‖x‖)] at hh
    linarith

theorem weighted_cross_bound (A T F:EndOp E) (L W:ℝ) (hL:0≤L) (hW:0≤W)
    (ht:∀ y:E, ‖(gramDHalfInv A*T*gramDHalfInv A) y‖≤L*‖y‖)
    (hf:∀ y:E, ‖(gramDHalf A*F*gramDHalfInv A) y‖≤W*‖y‖)
    (x:E) : |(Inner.inner ℂ (T x) (F x)).re|≤L*W*‖gramDHalf A x‖^2 := by
  have he : Inner.inner ℂ (T x) (F x)=Inner.inner ℂ (gramDHalfInv A (T x)) (gramDHalf A (F x)) := by
    unfold gramDHalfInv
    rw [spectralDiag_inner,← gramDHalfInv,← mul_apply_eq_comp,gramDHalfInv_inverse,one_apply_eq_self]
  have ht' : ‖gramDHalfInv A (T x)‖≤L*‖gramDHalf A x‖ := by
    have hh := ht (gramDHalf A x)
    have hinv : gramDHalfInv A (gramDHalf A x)=x := by rw [← mul_apply_eq_comp,gramDHalfInv_inverse,one_apply_eq_self]
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hinv] at hh
    exact hh
  have hf' : ‖gramDHalf A (F x)‖≤W*‖gramDHalf A x‖ := by
    have hh := hf (gramDHalf A x)
    have hinv : gramDHalfInv A (gramDHalf A x)=x := by rw [← mul_apply_eq_comp,gramDHalfInv_inverse,one_apply_eq_self]
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hinv] at hh
    exact hh
  rw [he]
  calc
    _ ≤ ‖Inner.inner ℂ (gramDHalfInv A (T x)) (gramDHalf A (F x))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖gramDHalfInv A (T x)‖*‖gramDHalf A (F x)‖ := norm_inner_le_norm _ _
    _ ≤ (L*‖gramDHalf A x‖)*(W*‖gramDHalf A x‖) := mul_le_mul ht' hf' (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem conjugation_residual_of_norms (A T F:EndOp E) (L W H u:ℝ)
    (hL:0≤L) (hW:0≤W) (hH:0≤H) (hu:0≤u) (hu1:u≤1)
    (ht:∀ y:E, ‖(gramDHalfInv A*T*gramDHalfInv A) y‖≤L*‖y‖)
    (hf:∀ y:E, ‖(gramDHalf A*F*gramDHalfInv A) y‖≤W*u*‖y‖)
    (he:∀ y:E, ‖F y‖≤H*u*‖y‖)
    (hT:∀ y:E, |‖T y‖^2-‖gramD A y‖^2|≤2*‖y‖^2)
    (x:E) :
    |‖(T+F) x‖^2-‖gramD A x‖^2|≤
      (2+H^2)*‖x‖^2+2*L*W*u*‖gramDHalf A x‖^2 := by
  have hc := weighted_cross_bound A T F L (W*u) hL (by positivity) ht hf x
  have hF : ‖F x‖^2≤H^2*‖x‖^2 := by
    have h := he x
    have hh : ‖F x‖≤H*‖x‖ := h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (show 0≤H*‖x‖ by positivity)])
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [LinearMap.add_apply,norm_add_sq (𝕜:=ℂ)]
  have hsplit : ‖T x‖^2+2*(Inner.inner ℂ (T x) (F x)).re+‖F x‖^2-‖gramD A x‖^2=
      (‖T x‖^2-‖gramD A x‖^2+2*(Inner.inner ℂ (T x) (F x)).re)+‖F x‖^2 := by ring
  change |‖T x‖^2+2*(Inner.inner ℂ (T x) (F x)).re+‖F x‖^2-‖gramD A x‖^2|≤_
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_add_le (‖T x‖^2-‖gramD A x‖^2) (2*(Inner.inner ℂ (T x) (F x)).re)
  rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at h1
  rw [abs_of_nonneg (sq_nonneg ‖F x‖)]
  linarith [hT x,hc,hF]

end
end YangEvenCuts
