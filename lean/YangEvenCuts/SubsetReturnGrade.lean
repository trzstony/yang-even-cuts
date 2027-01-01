import YangEvenCuts.SubsetShiftOverlap
import YangEvenCuts.SubsetPhaseUndo
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

theorem subset_overlap_phase {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x q:E) (hx:‖x‖≤1) (hq:‖q‖=1) (η:ℝ) (hη:0≤η) (h:1-η≤‖Inner.inner ℂ q x‖):
    ∃ ζ:ℂ,‖ζ‖=1 ∧ ‖x-ζ • q‖≤Real.sqrt (2*η):=by
  let a:=Inner.inner ℂ q x
  by_cases ha:a=0
  · have η1:1≤η:=by change _≤‖a‖ at h; rw [ha,norm_zero] at h; linarith
    refine ⟨1,by simp,?_⟩
    rw [one_smul]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),norm_sub_sq (𝕜:=ℂ)]
    have H:Inner.inner ℂ x q=0:=by rw [←inner_conj_symm]; exact congrArg star ha |>.trans (by simp)
    simp only [H,map_zero,mul_zero,sub_zero,hq,one_pow]
    have hx2:‖x‖^2≤1:=by nlinarith [mul_le_of_le_one_right (norm_nonneg x) hx]
    linarith
  · let ζ:=a/(‖a‖:ℂ)
    have hn:0<‖a‖:=norm_pos_iff.mpr ha
    have hζ:‖ζ‖=1:=by unfold ζ; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_self hn.ne']
    have H:(Inner.inner ℂ (ζ • q) x).re=‖a‖:=by
      rw [inner_smul_left]
      change (star ζ*a).re=‖a‖
      unfold ζ
      rw [Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm (starRingEnd ℂ a) a,Complex.mul_conj']
      have hnn:(‖a‖:ℂ)≠0:=by exact_mod_cast hn.ne'
      rw [pow_two,mul_div_cancel_right₀ _ hnn,Complex.ofReal_re]
    refine ⟨ζ,hζ,?_⟩
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),norm_sub_sq (𝕜:=ℂ),norm_smul,hζ,hq,mul_one,one_pow]
    have H' : (Inner.inner ℂ x (ζ • q)).re=‖a‖:=by
      rw [←inner_conj_symm]
      exact H
    change ‖x‖^2-2*(Inner.inner ℂ x (ζ • q)).re+1≤_
    rw [H']
    have hx2:‖x‖^2≤1:=by nlinarith [mul_le_of_le_one_right (norm_nonneg x) hx]
    change 1-η≤‖a‖ at h
    linarith

variable {n:ℕ}
theorem subsetReturn_grade (w:Form (2*n) 2) (r j:ℕ) (q:ℕ→PlaneFock n)
    (X:PlaneFock n) (hNX:‖X‖≤1) (u eps:ℝ) (heps:eps≤1/2) (R:ℝ) (hR:0<R)
    (hcentral:pairCentralProj (twoFormLower w) R eps X=X)
    (p ζ:ℂ) (hp:‖p‖=1) (hζ:‖ζ‖=1) (hqr:‖q r‖=1) (hqj:‖q j‖=1)
    (e d f c:ℝ) (he:0≤e) (hd:0≤d)
    (hclose:‖transportShift (transportP w R) ((j:ℤ)-r) (transportPhase (twoFormLower w) R u X)-ζ • q j‖≤d)
    (hup:∀ k:ℕ,min r j≤k→k<max r j→‖transportPolar (transportP w R) (q k)-p • q (k+1)‖≤e)
    (hdown:∀ k:ℕ,min r j≤k→k<max r j→‖star (transportPolar (transportP w R)) (q (k+1))-star p • q k‖≤e)
    (hres:‖transportB w R (q r)-(c:ℂ) • q r‖≤f):
    ∃ ξ:ℂ,‖ξ‖=1 ∧ ‖X-ξ • q r‖≤Real.sqrt (2*(d+(((j:ℤ)-r).natAbs:ℝ)*e))+|u| * f:=by
  let x:=transportPhase (twoFormLower w) R u X
  have hx:‖x‖≤1:=by unfold x; rw [transportPhase_norm]; exact hNX
  have H:=subset_shift_overlap (transportP w R) q r j x hx hqr hqj p hp ζ hζ e d hclose hup hdown
  obtain ⟨ξ,hξ,hclose'⟩:=subset_overlap_phase x (q r) hx hqr (d+(((j:ℤ)-r).natAbs:ℝ)*e) (by positivity) (by linarith only [H])
  refine ⟨ξ*subsetClipPhase u c,by rw [norm_mul,hξ,subsetClipPhase_norm,mul_one],?_⟩
  exact subsetUndo_close w R u c eps hR heps X (q r) hcentral ξ hξ _ f hclose' hres

end YangEvenCuts
