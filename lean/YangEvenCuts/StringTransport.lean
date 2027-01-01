import YangEvenCuts.StringAreaPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem stringQuadratic_psd (b c d:ℝ) (hb:0≤b) (hc:0≤c) (hd:0≤d)
    (H:∀ t:ℝ,2*t*b≤c+t^2*d*b):b≤c*d:=by
  by_cases h:d=0
  · subst d
    by_cases hb0:b=0
    · simp [hb0]
    · have hbp:0<b:=lt_of_le_of_ne hb (Ne.symm hb0)
      have H' := H ((c+1)/(2*b))
      rw [mul_zero,zero_mul,add_zero] at H'
      have he:2*((c+1)/(2*b))*b=c+1:=by field_simp
      rw [he] at H'
      linarith
  · have hdp:0<d:=lt_of_le_of_ne hd (Ne.symm h)
    have H':=H (1/d)
    have he:2*(1/d)*b-(1/d)^2*d*b=b/d:=by field_simp <;> ring
    have H'':b/d≤c:=by linarith only [H',he]
    exact (div_le_iff₀ hdp).mp H''

theorem string_orthogonal_defect (T:E→ₗ[ℂ] F) (S:Submodule ℂ E)
    (hT:∀ x∈S,‖T x‖≤‖x‖) (e g:E) (he:e∈S) (hg:g∈S)
    (he1:‖e‖=1) (hg1:‖g‖=1) (hge:Inner.inner ℂ g e=0):
    ‖Inner.inner ℂ (T g) (T e)‖^2≤(1-‖T e‖^2)*(1-‖T g‖^2):=by
  let b:=Inner.inner ℂ (T g) (T e)
  have hTe:=hT e he
  have hTg:=hT g hg
  rw [he1] at hTe
  rw [hg1] at hTg
  have he2:‖T e‖^2≤1:=by nlinarith [norm_nonneg (T e)]
  have hg2:‖T g‖^2≤1:=by nlinarith [norm_nonneg (T g)]
  apply (stringQuadratic_psd (‖b‖^2) (1-‖T g‖^2) (1-‖T e‖^2) (sq_nonneg _) (sub_nonneg.mpr hg2) (sub_nonneg.mpr he2) ?_).trans_eq
  · ring
  intro t
  let a:ℂ:=(t:ℂ)*star b
  have hx:g+a • e∈S:=S.add_mem hg (S.smul_mem a he)
  have H:=pow_le_pow_left₀ (norm_nonneg _) (hT _ hx) 2
  rw [map_add,map_smul,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),inner_smul_right,inner_smul_right,
      hge,mul_zero,norm_smul,norm_smul,hg1,he1,one_pow,mul_one] at H
  have hcross:(a*b).re=t*‖b‖^2:=by
    unfold a
    rw [mul_assoc,Complex.star_def,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  have ha:‖a‖^2=t^2*‖b‖^2:=by
    unfold a
    rw [norm_mul,mul_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change ‖T g‖^2+2*(a*b).re+ (‖a‖*‖T e‖)^2≤1+2*(0:ℂ).re+‖a‖^2 at H
  rw [hcross,mul_pow,ha] at H
  simp only [Complex.zero_re,mul_zero,add_zero] at H
  linarith only [H]

theorem stringTransport_finite (T:E→ₗ[ℂ] F) (S:Submodule ℂ E)
    (hT:∀ x∈S,‖T x‖≤‖x‖) (e g:E) (he:e∈S) (hg:g∈S)
    (he1:‖e‖=1) (hg1:‖g‖=1) (hge:Inner.inner ℂ g e=0)
    (B:ℝ) (harea:stringArea (T g) (T e)≤B) (hpos:0<‖T e‖^2):
    ‖T g‖^2≤(B+1-‖T e‖^2)/‖T e‖^2 ∧
      ‖Inner.inner ℂ (T g) (T e)‖^2≤1-‖T e‖^2:=by
  have HD:=string_orthogonal_defect T S hT e g he hg he1 hg1 hge
  have hTe:=hT e he
  rw [he1] at hTe
  have he2:‖T e‖^2≤1:=by nlinarith [norm_nonneg (T e)]
  have HH:‖Inner.inner ℂ (T g) (T e)‖^2≤1-‖T e‖^2:=by
    have H:=mul_nonneg (sub_nonneg.mpr he2) (sq_nonneg ‖T g‖)
    nlinarith only [HD,H]
  refine ⟨(le_div_iff₀ hpos).mpr ?_,HH⟩
  unfold stringArea at harea
  linarith only [harea,HH]

end

variable {n:ℕ}
theorem stringMap_transport (v:Form (2*n) 2) (hv:IsUnit v) (hn:2≤n) (p k:ℕ)
    (h:p+k≤n) (hp:0<p+k)
    (e g:PlaneFock n) (he:e∈stringGrade n p) (hg:g∈stringGrade n p)
    (he1:‖e‖=1) (hg1:‖g‖=1) (hge:Inner.inner ℂ g e=0)
    (hpos:0<‖stringMap v p k e‖^2):
    ‖stringMap v p k g‖^2≤(stringB n p k+1-‖stringMap v p k e‖^2)/‖stringMap v p k e‖^2 ∧
    ‖Inner.inner ℂ (stringMap v p k g) (stringMap v p k e)‖^2≤1-‖stringMap v p k e‖^2:=by
  have H:=stringMap_area v hv hn p k h hp g e hg he
  rw [stringArea_orthogonal _ _ hge,he1,hg1,one_pow,mul_one,mul_one] at H
  exact stringTransport_finite (stringMap v p k) (stringGrade n p) (stringMap_contraction v hv p k h)
    e g he hg he1 hg1 hge (stringB n p k) H hpos

end YangEvenCuts
