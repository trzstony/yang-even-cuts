import YangEvenCuts.PairCentralSpectral
import YangEvenCuts.GradeGramD
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem pairCentral_normalize_close (x y:E) (hx:‖x‖=1) (hy:‖x-y‖<1) :
    ‖((‖y‖⁻¹:ℝ):ℂ) • y‖=1 ∧
    ‖((‖y‖⁻¹:ℝ):ℂ) • y-x‖≤2*‖x-y‖ := by
  have hy0:0<‖y‖:=by
    have h:=abs_norm_sub_norm_le x y
    rw [hx] at h
    have h':1-‖y‖≤‖x-y‖:=(le_abs_self _).trans h
    linarith
  let c:ℂ:=((‖y‖⁻¹:ℝ):ℂ)
  have hc:‖c‖=‖y‖⁻¹:=by simp [c,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hy0.le)]
  constructor
  · rw [norm_smul,hc,inv_mul_cancel₀ hy0.ne']
  · have hd:‖c • y-y‖=|1-‖y‖|:=by
      rw [show c • y-y=(c-1) • y by rw [sub_smul,one_smul],norm_smul]
      rw [show c-(1:ℂ)=((‖y‖⁻¹-1:ℝ):ℂ) by simp [c],Complex.norm_real,Real.norm_eq_abs]
      calc
        _=|(‖y‖⁻¹-1)*‖y‖|:=by rw [abs_mul,abs_of_nonneg hy0.le]
        _= _:=by rw [sub_mul,inv_mul_cancel₀ hy0.ne',one_mul]
    calc
      ‖c • y-x‖=‖(c • y-y)+(y-x)‖:=by congr 1; abel
      _≤‖c • y-y‖+‖y-x‖:=norm_add_le _ _
      _=|1-‖y‖|+‖x-y‖:=by rw [hd,norm_sub_rev]
      _≤_:=by have h:=abs_norm_sub_norm_le x y; rw [hx] at h; linarith

end

section
variable {n k:ℕ}
noncomputable local instance realHilbertPCS (d k:ℕ) : InnerProductSpace ℝ (HilbertForm d k) :=
  InnerProductSpace.complexToReal

noncomputable def centralGradeProj (w:Form (2*n) 2) (R eps:ℝ):
    HilbertForm (2*n) k→ₗ[ℝ] HilbertForm (2*n) k :=
  gradeSpectral w (fun z=>if 1-eps≤(z-1)/R ∧ (z-1)/R≤1+eps then 1 else 0)

theorem centralGradeProj_embed (w:Form (2*n) 2) (R eps:ℝ) (x:HilbertForm (2*n) k) :
    gradeEmbed (WithLp.ofLp (centralGradeProj w R eps x)) =
      pairCentralProj (twoFormLower w) R eps (gradeEmbed (WithLp.ofLp x)) :=
  gradeSpectral_embed w _ x

theorem centralGradeProj_idem (w:Form (2*n) 2) (R eps:ℝ) (x:HilbertForm (2*n) k) :
    centralGradeProj w R eps (centralGradeProj w R eps x)=centralGradeProj w R eps x := by
  apply WithLp.ofLp_injective
  apply gradeEmbed_injective
  rw [centralGradeProj_embed,centralGradeProj_embed,pairCentralProj_idem]

end
end YangEvenCuts
