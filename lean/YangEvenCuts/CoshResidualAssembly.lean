import YangEvenCuts.ConjugationResidual
import YangEvenCuts.OrderedComparisonAssembly
import YangEvenCuts.TwoFormCommutator
import YangEvenCuts.TwoFormNilpotent

/-! Exact weighted differential residual and comparison. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
open Set
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem coshQuad_as_half_norm (A:EndOp E) (x:E) (u:ℝ) :
    coshQuad A x u=‖coshHalf A u x‖^2 := by
  rw [coshQuad_as_inner,coshHalf,spectralDiag_norm_sq,← spectralDiag_mul,← coshHalf,coshHalf_sq]

theorem coshQuadSecond_as_norm (A:EndOp E) (x:E) (u:ℝ) :
    coshQuadSecond A x u=‖gramD A (coshHalf A u x)‖^2 := by
  rw [← mul_apply_eq_comp,gramD,coshHalf,spectralDiag_mul,spectralDiag_norm_sq,spectralDiag_quadratic]
  unfold coshQuadSecond
  apply Finset.sum_congr rfl
  intro i _
  have h : (coshHalfFun u (gramEigenvalues A i+1))^2=Real.cosh (u*spectralRate A i) :=
    Real.sq_sqrt (Real.cosh_pos _).le
  unfold spectralRate at *
  rw [show (Real.sqrt (gramEigenvalues A i+1)*coshHalfFun u (gramEigenvalues A i+1))*
      (Real.sqrt (gramEigenvalues A i+1)*coshHalfFun u (gramEigenvalues A i+1))=
      (Real.sqrt (gramEigenvalues A i+1))^2*(coshHalfFun u (gramEigenvalues A i+1))^2 by ring,h]

theorem coshQuadPrime_lower (A:EndOp E) (x:E) (u:ℝ) (hu:0≤u) (hu1:u≤1/2) :
    (u/2)*‖gramDHalf A (coshHalf A u x)‖^2≤coshQuadPrime A x u := by
  rw [← mul_apply_eq_comp,gramDHalf,coshHalf,spectralDiag_mul,spectralDiag_norm_sq,spectralDiag_quadratic,Finset.mul_sum]
  unfold coshQuadPrime
  apply Finset.sum_le_sum
  intro i _
  let d := spectralRate A i
  have hd : 1≤d := by
    unfold d spectralRate
    calc
      1=Real.sqrt 1 := Real.sqrt_one.symm
      _≤_ := Real.sqrt_le_sqrt (by linarith [gramEigenvalues_nonneg A i])
  have hd0 : 0≤d := by linarith
  have ht : u≤u*d := by nlinarith [mul_nonneg hu (show 0≤d-1 by linarith)]
  have hr := sinh_cosh_ratio_lower (u*d) u hu hu1 ht
  have h := (le_div_iff₀ (Real.cosh_pos (u*d))).mp hr
  have hh : (Real.sqrt d*coshHalfFun u (gramEigenvalues A i+1))*
      (Real.sqrt d*coshHalfFun u (gramEigenvalues A i+1))=d*Real.cosh (u*d) := by
    rw [show (Real.sqrt d*coshHalfFun u (gramEigenvalues A i+1))*
      (Real.sqrt d*coshHalfFun u (gramEigenvalues A i+1))=(Real.sqrt d)^2*(coshHalfFun u (gramEigenvalues A i+1))^2 by ring,
      Real.sq_sqrt hd0,coshHalfFun,Real.sq_sqrt (Real.cosh_pos _).le]
    rfl
  change u/2*((Real.sqrt d*coshHalfFun u (gramEigenvalues A i+1))*
      (Real.sqrt d*coshHalfFun u (gramEigenvalues A i+1))*‖(gramBasis A).repr x i‖^2)≤_
  rw [hh]
  have h' := mul_le_mul_of_nonneg_left h hd0
  calc
    _ = (d*(u/2*Real.cosh (u*d)))*‖(gramBasis A).repr x i‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' (sq_nonneg _)

theorem coshHalf_conjugate_apply (A T:EndOp E) (u:ℝ) (x:E) :
    (T+conjugationError A T u) (coshHalf A u x)=coshHalf A u (T x) := by
  rw [conjugationError_eq,mul_apply_eq_comp,mul_apply_eq_comp,← mul_apply_eq_comp (coshHalfInv A u),
    coshHalfInv_inverse,one_apply_eq_self]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem signed_cosh_residual (A T:EndOp E) (K u:ℝ) (hK:0≤K) (hu:0≤u) (hu1:u≤1/2)
    (hsmall:K*(u+u^2)≤1/2)
    (hres:∀ y:E, |‖(T+conjugationError A T u) y‖^2-‖gramD A y‖^2|≤
      K*‖y‖^2+(K/2)*u*‖gramDHalf A y‖^2)
    (x:E) :
    coshCompare A K (T x) u≤coshCompareSecond A K x u ∧
      coshCompareSecond A (-K) x u≤coshCompare A (-K) (T x) u := by
  let y := coshHalf A u x
  have h := hres (coshHalf A u x)
  rw [coshHalf_conjugate_apply,← coshQuad_as_half_norm A (T x) u,
    ← coshQuadSecond_as_norm A x u,← coshQuad_as_half_norm A x u] at h
  have hp := coshQuadPrime_lower A x u hu hu1
  have hG : 0≤coshQuad A x u := by rw [coshQuad_as_half_norm]; positivity
  have hP : 0≤coshQuadPrime A x u := le_trans (by positivity) hp
  have hb : K*coshQuad A x u+(K/2)*u*‖gramDHalf A (coshHalf A u x)‖^2≤
      K*coshQuad A x u+K*coshQuadPrime A x u := by
    nlinarith [mul_le_mul_of_nonneg_left hp hK]
  have hA := abs_le.mp (h.trans hb)
  have hg : 0≤K*(u+u^2) := by positivity
  have hgp : 0≤compareScalar K u ∧ compareScalar K u≤2 := by unfold compareScalar; constructor <;> linarith
  have hgm : 0≤compareScalar (-K) u ∧ compareScalar (-K) u≤2 := by unfold compareScalar; constructor <;> nlinarith
  have hR : 0≤K*coshQuad A x u+K*coshQuadPrime A x u := by positivity
  have hplus := mul_le_mul_of_nonneg_left hA.2 hgp.1
  have hminus := mul_le_mul_of_nonneg_left hA.1 hgm.1
  have h2p := mul_le_mul_of_nonneg_right hgp.2 hR
  have h2m := mul_le_mul_of_nonneg_right hgm.2 hR
  have haux : 0≤K*u*coshQuadPrime A x u := by positivity
  constructor
  · unfold coshCompare coshCompareSecond
    nlinarith only [hplus,h2p,haux]
  · unfold coshCompare coshCompareSecond
    nlinarith only [hminus,h2m,haux]

end
end YangEvenCuts

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
open Set
noncomputable def orderedK : ℝ :=
  2+errorGlobalConstant^2+4*weightedLetterConstant*weightedErrorConstant

theorem weighted_constants_nonneg :
    0≤errorGlobalConstant ∧ 0≤weightedLetterConstant ∧ 0≤weightedErrorConstant := by
  have hpos (c:ℝ) (hc:0<c) : 0≤1-Real.exp (-c) := by
    have h := Real.exp_le_exp.mpr (show -c≤0 by linarith)
    rw [Real.exp_zero] at h
    linarith
  have h1 := hpos halfCommRate halfCommRate_pos
  have h2 := hpos decayRate decayRate_pos
  have h3 := hpos (halfCommRate/2) (by linarith [halfCommRate_pos])
  have h4 := errorBlockConstant_pos
  have h5 := halfCommRate_pos
  have h6 := decayRate_pos
  unfold errorGlobalConstant weightedLetterConstant weightedErrorConstant
  exact ⟨by positivity,by positivity,by positivity⟩

theorem orderedK_pos : 0<orderedK := by
  have ⟨hH,hL,hW⟩ := weighted_constants_nonneg
  unfold orderedK
  nlinarith [sq_nonneg errorGlobalConstant,mul_nonneg hL hW]

noncomputable def orderedRadius : ℝ := min (1/2) (min commDecayRate ((4*orderedK)⁻¹))

theorem orderedRadius_pos : 0<orderedRadius := by
  have := orderedK_pos
  have := commDecayRate_pos
  unfold orderedRadius
  positivity

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem ordered_power_bound (A:EndOp E) (b:Bool) (m:ℕ)
    (hnil:alLetter A b ^ (m+1)=0)
    (hIter:∀ v:List Bool, ∀ x:E, ‖alIter A v x‖≤2^v.length*‖x‖)
    (x:E) (u:ℝ) (hu:u∈Icc 0 orderedRadius) :
    expGramQuad A x u/4≤orderedH (alLetter A b) m x u ∧
      orderedH (alLetter A b) m x u≤2*expGramQuad A x u := by
  have hK := orderedK_pos
  have ha := orderedRadius_pos
  have ha1 : orderedRadius≤1/2 := min_le_left _ _
  have hac : orderedRadius≤commDecayRate := (min_le_right _ _).trans (min_le_left _ _)
  have hak : orderedRadius≤(4*orderedK)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hka : orderedK*orderedRadius≤1/4 := by
    have h := mul_le_mul_of_nonneg_left hak hK.le
    have hh : orderedK*(4*orderedK)⁻¹=1/4 := by field_simp
    rwa [hh] at h
  have hsmall : orderedK*(orderedRadius+orderedRadius^2)≤1/2 := by
    have hh : orderedK*orderedRadius^2≤orderedK*orderedRadius := by
      nlinarith [mul_nonneg (mul_nonneg hK.le ha.le) (show 0≤1-orderedRadius by linarith)]
    linarith
  have ⟨hH,hL,hW⟩ := weighted_constants_nonneg
  have hJ (y:E) : ‖alJ A y‖≤‖y‖ := by simpa [alIter] using hIter [] y
  have residual (v:ℝ) (hv:v∈Icc 0 orderedRadius) (y:E) :
      |‖(alLetter A b+conjugationError A (alLetter A b) v) y‖^2-‖gramD A y‖^2|≤
        orderedK*‖y‖^2+(orderedK/2)*v*‖gramDHalf A y‖^2 := by
    have hv1 : v≤1 := by linarith [hv.2]
    have hvc : v≤commDecayRate := hv.2.trans hac
    have hh := conjugation_residual_of_norms A (alLetter A b) (conjugationError A (alLetter A b) v)
      weightedLetterConstant weightedErrorConstant errorGlobalConstant v hL hW hH hv.1 hv1
      (weighted_letter_norm_global A hIter b)
      (weighted_error_norm_global A hIter b v hv.1 hv1 hvc)
      (error_norm_global A hIter b v hv.1 hv1 hvc) (alLetter_sq_error A hJ b) y
    refine hh.trans ?_
    unfold orderedK
    have hp := mul_nonneg (mul_nonneg hL hW) (sq_nonneg ‖y‖)
    have hq := mul_nonneg (show 0≤2+errorGlobalConstant^2 by positivity) (mul_nonneg hv.1 (sq_nonneg ‖gramDHalf A y‖))
    nlinarith
  have signed (v:ℝ) (hv:v∈Icc 0 orderedRadius) (y:E) :=
    signed_cosh_residual A (alLetter A b) orderedK v hK.le hv.1 (hv.2.trans ha1)
      ((mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (show 0≤orderedRadius+v by linarith [hv.1])]) hK.le).trans hsmall)
      (residual v hv) y
  exact ordered_comparison_from_residual A (alLetter A b) m hnil orderedRadius orderedK ha.le hK.le hsmall
    (fun y v hv => (signed v hv y).1) (fun y v hv => (signed v hv y).2) x u hu

end

/-- Lemma 4.1 for the actual arbitrary unit two-form contraction or its
adjoint on the full fermionic Fock space, with an absolute positive radius. -/
theorem twoForm_ordered_power {n:ℕ} (w:Form (2*n) 2) (hw:IsUnit w)
    (b:Bool) (x:PlaneFock n) (u:ℝ) (hu:u∈Icc 0 orderedRadius) :
    expGramQuad (twoFormLower w) x u/4≤orderedH (alLetter (twoFormLower w) b) n x u ∧
      orderedH (alLetter (twoFormLower w) b) n x u≤2*expGramQuad (twoFormLower w) x u := by
  apply ordered_power_bound _ _ _ _ (twoFormLower_iter_bound w hw) _ _ hu
  cases b
  · exact twoFormLower_nilpotent w
  · exact twoFormUpper_nilpotent w

#print axioms twoForm_ordered_power
end YangEvenCuts
