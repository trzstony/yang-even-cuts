import YangEvenCuts.ContractionErrorScaling
import YangEvenCuts.QuadraticRankOne

/-! Uniform quantitative rank-two obstruction, avoiding any use of the
operator norm of the rescaled contraction (which need not be bounded). -/
namespace YangEvenCuts
open scoped InnerProductSpace

theorem concentration_small_form_error (u p b:ℝ) (hu:0<u) (hp:0≤p)
    (hpu:p≤2*u/10000) (hb:0≤b) (hb2:b≤2) :
    32/u*p*b+640/u^2*p^2≤1/10 := by
  have hq : p/u≤2/10000 := by
    apply (div_le_iff₀ hu).mpr
    linarith
  have hq0 : 0≤p/u := div_nonneg hp hu.le
  have hq2 := pow_le_pow_left₀ hq0 hq 2
  have hqb := mul_le_mul hq hb2 hb (by norm_num : (0:ℝ)≤2/10000)
  have he : 32/u*p*b+640/u^2*p^2 =32*(p/u*b)+640*(p/u)^2 := by ring
  rw [he]
  nlinarith only [hq2,hqb]

theorem concentration_small_comm (R u p q:ℝ) (hR:0<R) (hu:0<u) (hp:0≤p) (hq:0≤q)
    (hpu:p≤u/10000) (hqu:q≤u/10000) (hRu:u≤8*Real.sqrt R) :
    2*p*q/R≤1/10 := by
  have hh := mul_le_mul hpu hqu hq (by positivity : 0≤u/10000)
  have hu2 := pow_le_pow_left₀ hu.le hRu 2
  rw [mul_pow,Real.sq_sqrt hR.le] at hu2
  apply (div_le_iff₀ hR).mpr
  nlinarith only [hh,hu2,hR]

theorem rankTwo_small_forms_impossible {n:ℕ} (R u:ℝ) (hR:0<R) (hu:0<u)
    (hRu:u≤8*Real.sqrt R) (x:PlaneFock n) (hx:‖x‖=1)
    (herr:∀ w:Form (2*n) 2, ‖centeredQuad (normalizedLower R w) x‖≤
      32/u*pairNorm w*‖normalizedLower R w x‖+640/u^2*(pairNorm w)^2)
    (v w:Form (2*n) 2) (hv:pairNorm v≤u/10000) (hw:pairNorm w≤u/10000)
    (ha:‖normalizedLower R v x‖=1) (hb:‖normalizedLower R w x‖=1)
    (hab:Inner.inner ℂ (normalizedLower R v x) (normalizedLower R w x)=0) : False := by
  let A := normalizedLower R v
  let B := normalizedLower R w
  have hε : ∀ f:Form (2*n) 2, pairNorm f≤2*u/10000 → ‖normalizedLower R f x‖≤2 →
      ‖centeredQuad (normalizedLower R f) x‖≤1/10 := by
    intro f hf hN
    exact (herr f).trans (concentration_small_form_error u _ _ hu (pairNorm_nonneg _) hf (norm_nonneg _) hN)
  have hAerr : ‖centeredQuad A x‖≤1/10 :=
    hε v (by linarith) (by rw [ha]; norm_num)
  have hBerr : ‖centeredQuad B x‖≤1/10 :=
    hε w (by linarith) (by rw [hb]; norm_num)
  have hABadd : ‖centeredQuad (A+B) x‖≤1/10 := by
    change ‖centeredQuad (normalizedLower R v+normalizedLower R w) x‖≤_
    rw [← normalizedLower_add]
    apply hε
    · exact (pairNorm_add_le v w).trans (by linarith)
    · rw [normalizedLower_add,LinearMap.add_apply]
      exact (norm_add_le _ _).trans (by rw [ha,hb]; norm_num)
  have hABsub : ‖centeredQuad (A-B) x‖≤1/10 := by
    change ‖centeredQuad (normalizedLower R v-normalizedLower R w) x‖≤_
    rw [← normalizedLower_sub]
    apply hε
    · exact (pairNorm_sub_le v w).trans (by linarith)
    · rw [normalizedLower_sub,LinearMap.sub_apply]
      exact (norm_sub_le _ _).trans (by rw [ha,hb]; norm_num)
  have hI : normalizedLower R ((-Complex.I) • w)=Complex.I • B := by
    rw [normalizedLower_smul,star_neg,Complex.star_def,Complex.conj_I,neg_neg]
  have hNI : pairNorm ((-Complex.I) • w)=pairNorm w := by
    rw [pairNorm_smul,norm_neg,Complex.norm_I,one_mul]
  have hBI : ‖normalizedLower R ((-Complex.I) • w) x‖=1 := by
    rw [hI,LinearMap.smul_apply,norm_smul,Complex.norm_I,one_mul]; exact hb
  have hABiadd : ‖centeredQuad (A+Complex.I • B) x‖≤1/10 := by
    change ‖centeredQuad (normalizedLower R v+Complex.I • B) x‖≤_
    rw [← hI,← normalizedLower_add]
    apply hε
    · exact (pairNorm_add_le _ _).trans (by rw [hNI]; linarith)
    · rw [normalizedLower_add,LinearMap.add_apply]
      exact (norm_add_le _ _).trans (by rw [ha,hBI]; norm_num)
  have hABisub : ‖centeredQuad (A-Complex.I • B) x‖≤1/10 := by
    change ‖centeredQuad (normalizedLower R v-Complex.I • B) x‖≤_
    rw [← hI,← normalizedLower_sub]
    apply hε
    · exact (pairNorm_sub_le _ _).trans (by rw [hNI]; linarith)
    · rw [normalizedLower_sub,LinearMap.sub_apply]
      exact (norm_sub_le _ _).trans (by rw [ha,hBI]; norm_num)
  have hcross := centeredCross_bound A B x (1/10) hABadd hABsub hABiadd hABisub
  have hAq : ‖star A (A x)-x‖≤1/10 := by
    unfold centeredQuad centeredCross at hAerr
    simp [inner_self_eq_norm_sq_to_K,show ‖A x‖=1 from ha] at hAerr
    simpa [div_eq_mul_inv] using hAerr
  have hBq : ‖star B (B x)-x‖≤1/10 := by
    unfold centeredQuad centeredCross at hBerr
    simp [inner_self_eq_norm_sq_to_K,show ‖B x‖=1 from hb] at hBerr
    simpa [div_eq_mul_inv] using hBerr
  have hABq : ‖star A (B x)‖≤1/10 := by
    unfold centeredCross at hcross
    rw [show Inner.inner ℂ (A x) (B x)=0 from hab,zero_smul,sub_zero] at hcross
    exact hcross
  have hcomm (f g:Form (2*n) 2) (hf:pairNorm f≤u/10000) (hg:pairNorm g≤u/10000) :
      ‖opComm (normalizedLower R f) (star (normalizedLower R g)) (B x)‖≤1/10 := by
    have hh := normalizedLower_mixedComm R hR f g (B x)
    rw [show ‖B x‖=1 from hb,mul_one] at hh
    exact hh.trans (concentration_small_comm R u _ _ hR hu (pairNorm_nonneg _) (pairNorm_nonneg _) hf hg hRu)
  have hc₁ : ‖(star B*A-A*star B) (B x)‖≤1/10 := by
    have he : star B*A-A*star B = -(opComm A (star B)) := by unfold opComm; abel
    rw [he,LinearMap.neg_apply,norm_neg]
    exact hcomm v w hv hw
  exact rankOne_two_images_impossible A B x (1/10) (by norm_num) (by norm_num)
    hx ha hb (normalizedLower_commute R v w) hAq hBq hABq hc₁ (hcomm v v hv hv)

end YangEvenCuts
