import YangEvenCuts.GramPolarization
import YangEvenCuts.TwoFormPolarization
import YangEvenCuts.MixedContractionComm

namespace YangEvenCuts
open scoped InnerProductSpace
noncomputable def normalizedLower {n:ℕ} (R:ℝ) (w:Form (2*n) 2) : FockOp n :=
  (((Real.sqrt R)⁻¹:ℝ):ℂ) • twoFormLower w

theorem normalizedLower_add {n:ℕ} (R:ℝ) (v w:Form (2*n) 2) :
    normalizedLower R (v+w)=normalizedLower R v+normalizedLower R w := by
  rw [normalizedLower,twoFormLower_add,smul_add]; rfl

theorem normalizedLower_sub {n:ℕ} (R:ℝ) (v w:Form (2*n) 2) :
    normalizedLower R (v-w)=normalizedLower R v-normalizedLower R w := by
  rw [normalizedLower,twoFormLower_sub,smul_sub]; rfl

theorem normalizedLower_smul {n:ℕ} (R:ℝ) (v:Form (2*n) 2) (c:ℂ) :
    normalizedLower R (c • v)=star c • normalizedLower R v := by
  unfold normalizedLower
  rw [twoFormLower_smul,smul_comm]

theorem normalizedLower_zero {n:ℕ} (R:ℝ) : normalizedLower R (0:Form (2*n) 2)=0 := by
  simp [normalizedLower,twoFormLower_zero]

theorem normalizedLower_norm {n:ℕ} (R:ℝ) (hR:0<R) (w:Form (2*n) 2) (x:PlaneFock n) :
    ‖normalizedLower R w x‖=‖twoFormLower w x‖/Real.sqrt R := by
  rw [normalizedLower,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg R)),div_eq_mul_inv,mul_comm]

theorem normalizedLower_commute {n:ℕ} (R:ℝ) (v w:Form (2*n) 2) :
    normalizedLower R v * normalizedLower R w=normalizedLower R w * normalizedLower R v := by
  unfold normalizedLower
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [twoFormLower_commute v w]

theorem centeredQuad_scale {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A:EndOp E) (c:ℂ) (x:E) :
    centeredQuad (c • A) x=((‖c‖^2:ℝ):ℂ) • centeredQuad A x := by
  unfold centeredQuad centeredCross
  simp only [star_smul,LinearMap.smul_apply,map_smul,inner_smul_left,inner_smul_right,smul_sub,smul_smul]
  have hc : c*star c=((‖c‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]
  change (c*star c) • (star A) (A x) - (c*(star c*Inner.inner ℂ (A x) (A x))) • x = _
  rw [←mul_assoc,hc]

theorem normalizedLower_centeredQuad {n:ℕ} (R:ℝ) (hR:0<R) (w:Form (2*n) 2) (x:PlaneFock n) :
    centeredQuad (normalizedLower R w) x =
      ((R⁻¹:ℝ):ℂ) • alN (twoFormLower w) x -
        (((‖twoFormLower w x‖/Real.sqrt R)^2:ℝ):ℂ) • x := by
  unfold centeredQuad centeredCross
  have hc : (((Real.sqrt R)⁻¹:ℝ):ℂ) * (((Real.sqrt R)⁻¹:ℝ):ℂ)=((R⁻¹:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← mul_inv_rev,Real.mul_self_sqrt hR.le]
  have hd : star (normalizedLower R w) (normalizedLower R w x)=((R⁻¹:ℝ):ℂ) • alN (twoFormLower w) x := by
    simp only [normalizedLower,star_smul,Complex.star_def,Complex.conj_ofReal,LinearMap.smul_apply,map_smul,smul_smul,hc,alN,mul_apply_eq_comp]
  rw [hd,inner_self_eq_norm_sq_to_K,normalizedLower_norm R hR,Complex.ofReal_pow]
  rfl

theorem normalizedLower_mixedComm {n:ℕ} (R:ℝ) (hR:0<R) (v w:Form (2*n) 2) (x:PlaneFock n) :
    ‖opComm (normalizedLower R v) (star (normalizedLower R w)) x‖≤
      2*Real.sqrt (normSq v)*Real.sqrt (normSq w)*‖x‖/R := by
  have hc : (((Real.sqrt R)⁻¹:ℝ):ℂ) * (((Real.sqrt R)⁻¹:ℝ):ℂ)=((R⁻¹:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← mul_inv_rev,Real.mul_self_sqrt hR.le]
  simp only [normalizedLower,star_smul,Complex.star_def,Complex.conj_ofReal,opComm_smul_left,opComm_smul_right,smul_smul,hc]
  change ‖(((R⁻¹:ℝ):ℂ) • mixedTwoComm v w) x‖≤_
  rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  calc
    _ ≤ R⁻¹*(2*Real.sqrt (normSq v)*Real.sqrt (normSq w)*‖x‖) :=
      mul_le_mul_of_nonneg_left (mixedTwoComm_bound v w x) (inv_nonneg.mpr hR.le)
    _ = _ := by ring

end YangEvenCuts
