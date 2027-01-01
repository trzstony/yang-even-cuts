import YangEvenCuts.StringTransport
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem string_defect_inner (T:E→ₗ[ℂ] F) (S:Submodule ℂ E)
    (hT:∀ x∈S,‖T x‖≤‖x‖) (e g:E) (he:e∈S) (hg:g∈S):
    ‖Inner.inner ℂ g e-Inner.inner ℂ (T g) (T e)‖^2≤
      (‖e‖^2-‖T e‖^2)*(‖g‖^2-‖T g‖^2):=by
  let b:=Inner.inner ℂ (T g) (T e)-Inner.inner ℂ g e
  have hTe:=pow_le_pow_left₀ (norm_nonneg _) (hT e he) 2
  have hTg:=pow_le_pow_left₀ (norm_nonneg _) (hT g hg) 2
  rw [norm_sub_rev]
  apply (stringQuadratic_psd (‖b‖^2) (‖g‖^2-‖T g‖^2) (‖e‖^2-‖T e‖^2) (sq_nonneg _) (sub_nonneg.mpr hTg) (sub_nonneg.mpr hTe) ?_).trans_eq
  · ring
  intro t
  let a:ℂ:=(t:ℂ)*star b
  have hx:g+a • e∈S:=S.add_mem hg (S.smul_mem a he)
  have H:=pow_le_pow_left₀ (norm_nonneg _) (hT _ hx) 2
  rw [map_add,map_smul,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),inner_smul_right,inner_smul_right,norm_smul,norm_smul] at H
  have hcross:(a*Inner.inner ℂ (T g) (T e)).re-(a*Inner.inner ℂ g e).re=t*‖b‖^2:=by
    rw [←Complex.sub_re,←mul_sub]
    change (a*b).re=t*‖b‖^2
    unfold a
    rw [mul_assoc,Complex.star_def,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  have ha:‖a‖^2=t^2*‖b‖^2:=by
    unfold a
    rw [norm_mul,mul_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [mul_pow,mul_pow,ha] at H
  change ‖T g‖^2+2*(a*Inner.inner ℂ (T g) (T e)).re+t^2*‖b‖^2*‖T e‖^2≤
    ‖g‖^2+2*(a*Inner.inner ℂ g e).re+t^2*‖b‖^2*‖e‖^2 at H
  nlinarith only [H,hcross]

theorem string_comparable_overlap (T:E→ₗ[ℂ] F) (S:Submodule ℂ E)
    (hT:∀ x∈S,‖T x‖≤‖x‖) (e y:E) (he:e∈S) (hy:y∈S)
    (he1:‖e‖=1) (hy1:‖y‖=1)
    (β ε:ℝ) (hβ:0<β) (hε:0≤ε) (hε1:ε≤1)
    (hTe:1-ε≤‖T e‖^2) (hTy:1-ε≤‖T y‖^2)
    (harea:stringArea (T y) (T e)≤(1-β)*stringArea y e):
    β*(1-‖Inner.inner ℂ y e‖^2)≤5*ε:=by
  let a:=‖Inner.inner ℂ y e‖
  let c:=‖Inner.inner ℂ (T y) (T e)‖
  have hTeU:=hT e he
  have hTyU:=hT y hy
  rw [he1] at hTeU
  rw [hy1] at hTyU
  have hTe2:‖T e‖^2≤1:=by nlinarith [norm_nonneg (T e)]
  have hTy2:‖T y‖^2≤1:=by nlinarith [norm_nonneg (T y)]
  have hd:=string_defect_inner T S hT e y he hy
  rw [he1,hy1,one_pow] at hd
  have hd':‖Inner.inner ℂ y e-Inner.inner ℂ (T y) (T e)‖≤ε:=by
    apply le_of_sq_le_sq _ hε
    have hde:1-‖T e‖^2≤ε:=by linarith only [hTe]
    have hdy:1-‖T y‖^2≤ε:=by linarith only [hTy]
    simpa only [←pow_two] using hd.trans (mul_le_mul hde hdy (sub_nonneg.mpr hTy2) hε)
  have hc:c≤a+ε:=by
    have H:=norm_sub_norm_le (Inner.inner ℂ (T y) (T e)) (Inner.inner ℂ y e)
    rw [norm_sub_rev] at H
    unfold c a
    linarith only [H,hd']
  have ha:a≤1:=by simpa [a,hy1,he1] using norm_inner_le_norm (𝕜:=ℂ) y e
  have ha0:0≤a:=norm_nonneg _
  have hcsq:c^2≤a^2+3*ε:=by
    have H:=pow_le_pow_left₀ (norm_nonneg _) hc 2
    nlinarith only [H,mul_nonneg hε (sub_nonneg.mpr ha),mul_nonneg hε (sub_nonneg.mpr hε1)]
  unfold stringArea at harea
  rw [he1,hy1,one_pow,mul_one] at harea
  change ‖T y‖^2*‖T e‖^2-c^2≤(1-β)*(1-a^2) at harea
  have H: (1-ε)^2≤‖T y‖^2*‖T e‖^2:=by
    rw [pow_two]
    exact mul_le_mul hTy hTe (by linarith) (sq_nonneg _)
  change β*(1-a^2)≤5*ε
  nlinarith only [harea,H,hcsq,sq_nonneg ε]

theorem string_comparable_phase (T:E→ₗ[ℂ] F) (S:Submodule ℂ E)
    (hT:∀ x∈S,‖T x‖≤‖x‖) (e y:E) (he:e∈S) (hy:y∈S)
    (he1:‖e‖=1) (hy1:‖y‖=1)
    (β ε:ℝ) (hβ:0<β) (hε:0≤ε) (hε1:ε≤1)
    (hTe:1-ε≤‖T e‖^2) (hTy:1-ε≤‖T y‖^2)
    (harea:stringArea (T y) (T e)≤(1-β)*stringArea y e):
    ∃ ζ:ℂ,‖ζ‖=1∧‖y-ζ • e‖≤Real.sqrt (10*ε/β):=by
  have H:=string_comparable_overlap T S hT e y he hy he1 hy1 β ε hβ hε hε1 hTe hTy harea
  have Ha:‖Inner.inner ℂ y e‖≤1:=by simpa [he1,hy1] using norm_inner_le_norm (𝕜:=ℂ) y e
  have Hb:1-‖Inner.inner ℂ y e‖≤5*ε/β:=by
    apply (le_div_iff₀ hβ).mpr
    have HC:‖Inner.inner ℂ y e‖^2≤‖Inner.inner ℂ y e‖:=by nlinarith [norm_nonneg (Inner.inner ℂ y e)]
    have HD:=mul_le_mul_of_nonneg_left (show 1-‖Inner.inner ℂ y e‖≤1-‖Inner.inner ℂ y e‖^2 by linarith) hβ.le
    nlinarith only [HD,H]
  obtain ⟨ζ,hζ,hc⟩:=subset_overlap_phase y e hy1.le he1 (5*ε/β) (by positivity) (by rw [←inner_conj_symm (𝕜:=ℂ) e y,RCLike.norm_conj]; linarith only [Hb])
  refine ⟨ζ,hζ,hc.trans_eq ?_⟩
  congr 1
  ring

end

theorem stringB_pos (n p k:ℕ) (hn:2≤n) (hp:0<p):0<stringB n p k:=by
  unfold stringB
  have H:(2:ℝ)≤n:=by exact_mod_cast hn
  have HP:0<(p:ℝ):=by exact_mod_cast hp
  positivity [show 0<(n:ℝ)-1 by linarith]

theorem stringB_log_bound (n r s:ℕ) (hn:2≤n) (hs:0<s) (hr:r≤s) (hns:r+2*s≤n)
    (δ:ℝ) (hδ:0<δ) (hrel:δ≤(r:ℝ)/(s:ℝ)):
    Real.log (stringB n s r)≤ -δ/6+1/((n:ℝ)-1):=by
  have Hn:(2:ℝ)≤n:=by exact_mod_cast hn
  have Hs:0<(s:ℝ):=by exact_mod_cast hs
  have Hr:(r:ℝ)≤s:=by exact_mod_cast hr
  have Hns:(r:ℝ)+2*s≤n:=by exact_mod_cast hns
  have hN:0<(n:ℝ)-1:=by linarith
  have hN0:0<(n:ℝ):=by linarith
  have hlog₁:=Real.log_le_sub_one_of_pos (div_pos hN0 hN)
  have hlog₂:=Real.log_le_sub_one_of_pos (div_pos Hs (show 0<(s:ℝ)+r by positivity))
  have H1:Real.log ((n:ℝ)/((n:ℝ)-1))≤1/((n:ℝ)-1):=by
    convert hlog₁ using 1
    field_simp
    <;> ring
  have H2:Real.log ((s:ℝ)/((s:ℝ)+r))≤ -(r:ℝ)/((s:ℝ)+r):=by
    convert hlog₂ using 1
    field_simp
    <;> ring
  unfold stringB
  rw [mul_div_assoc,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have H3:=mul_le_mul_of_nonneg_left H1 (show 0≤(r:ℝ) by positivity)
  have H4:(r:ℝ)/((n:ℝ)-1)≤(r:ℝ)/(n:ℝ)+1/((n:ℝ)-1):=by
    apply (div_le_iff₀ hN).mpr
    have H: (r:ℝ)/(n:ℝ)≤1:=(div_le_iff₀ hN0).mpr (by linarith)
    have He:((r:ℝ)/n+1/((n:ℝ)-1))*((n:ℝ)-1)=(r:ℝ)-(r:ℝ)/n+1:=by field_simp <;> ring
    rw [He]
    linarith
  have H5:(r:ℝ)/n≤(r:ℝ)/((r:ℝ)+2*s):=div_le_div_of_nonneg_left (by positivity) (by positivity) Hns
  have H6:δ/6≤(r:ℝ)*s/(((s:ℝ)+r)*((r:ℝ)+2*s)):=by
    have HD:0<((s:ℝ)+r)*((r:ℝ)+2*s):=by positivity
    have Hrel:δ*(s:ℝ)≤r:=(le_div_iff₀ Hs).mp hrel
    have Hprod:((s:ℝ)+r)*((r:ℝ)+2*s)≤6*(s:ℝ)^2:=by
      have Hmul:=mul_le_mul (show (s:ℝ)+r≤2*s by linarith) (show (r:ℝ)+2*s≤3*s by linarith) (by positivity) (by positivity)
      nlinarith only [Hmul]
    apply (le_div_iff₀ HD).mpr
    have H:=mul_le_mul_of_nonneg_left Hprod (show 0≤δ/6 by positivity)
    have H':=mul_le_mul_of_nonneg_right Hrel Hs.le
    nlinarith only [H,H']
  have H7:(r:ℝ)/((s:ℝ)+r)-(r:ℝ)/((r:ℝ)+2*s)=(r:ℝ)*s/(((s:ℝ)+r)*((r:ℝ)+2*s)):=by
    field_simp
    <;> ring
  rw [mul_one_div] at H3
  have H8:(r:ℝ)/((r:ℝ)+2*s)+ -(r:ℝ)/((s:ℝ)+r)≤ -δ/6:=by
    rw [neg_div]
    linarith only [H6,H7]
  linarith only [H2,H3,H4,H5,H8]

end YangEvenCuts
