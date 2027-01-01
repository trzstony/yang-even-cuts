import YangEvenCuts.RankOneMoments

/-! Second and fourth spectral moments imply the scalar occupation-center
comparison and the centered Gram-vector estimate, with explicit constants. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def normalizedGramD (A:EndOp E) (R:ℝ) : EndOp E :=
  spectralDiag A fun z => Real.sqrt z/Real.sqrt R

theorem normalizedGramD_sq (A:EndOp E) (R:ℝ) (hR:0<R) :
    normalizedGramD A R * normalizedGramD A R = ((R⁻¹:ℝ):ℂ) • (alN A+1) := by
  have he : normalizedGramD A R = (((Real.sqrt R)⁻¹:ℝ):ℂ) • gramD A := by
    unfold normalizedGramD gramD
    rw [spectralDiag_real_smul]
    apply spectralDiag_congr
    intro i
    ring
  rw [he]
  change ((((Real.sqrt R)⁻¹:ℝ):ℂ) • gramD A) * ((((Real.sqrt R)⁻¹:ℝ):ℂ) • gramD A)=_
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,gramD_sq,← Complex.ofReal_mul]
  congr 1
  rw [← mul_inv_rev,Real.mul_self_sqrt hR.le]

theorem normalizedGramD_norm_sq (A:EndOp E) (R:ℝ) (hR:0<R) (x:E) :
    ‖normalizedGramD A R x‖^2=(‖A x‖^2+‖x‖^2)/R := by
  unfold normalizedGramD
  rw [spectralDiag_norm_sq,← spectralDiag_mul,← normalizedGramD,normalizedGramD_sq A R hR]
  rw [LinearMap.smul_apply,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [LinearMap.add_apply,one_apply_eq_self,inner_add_right,Complex.add_re,alN,mul_apply_eq_comp,
    LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
  rw [show (Inner.inner ℂ (A x) (A x)).re=‖A x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
    show (Inner.inner ℂ x x).re=‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  ring

theorem normalizedGram_centered_repr (A:EndOp E) (R m:ℝ) :
    normalizedGramD A R- (m:ℂ) • 1 = spectralDiag A (fun z => Real.sqrt z/Real.sqrt R-m) := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,
    one_apply_eq_self,smul_eq_mul,normalizedGramD,spectralDiag_repr,spectralDiag_repr,Complex.ofReal_sub]
  ring

theorem centeredGram_moment_norm (A:EndOp E) (R m:ℝ) (x:E) :
    ‖(normalizedGramD A R - (m:ℂ) • 1) x‖^2 =
      ∑ i,spectralWeights A x i*(spectralRate A i/Real.sqrt R-m)^2 := by
  rw [normalizedGram_centered_repr,spectralDiag_norm_sq,spectralDiag_quadratic]
  apply Finset.sum_congr rfl
  intro i _
  unfold spectralWeights spectralRate
  ring

theorem centeredGram_fourth_norm (A:EndOp E) (R m:ℝ) (x:E) :
    ‖(((normalizedGramD A R - (m:ℂ) • 1)^2 : EndOp E)) x‖^2 =
      ∑ i,spectralWeights A x i*(spectralRate A i/Real.sqrt R-m)^4 := by
  rw [normalizedGram_centered_repr,show (spectralDiag A (fun z => Real.sqrt z/Real.sqrt R-m))^2 =
    spectralDiag A (fun z => Real.sqrt z/Real.sqrt R-m)*spectralDiag A (fun z => Real.sqrt z/Real.sqrt R-m) from pow_two _,
    spectralDiag_mul,spectralDiag_norm_sq,spectralDiag_quadratic]
  apply Finset.sum_congr rfl
  intro i _
  unfold spectralWeights spectralRate
  ring

theorem gram_center_comparison (A:EndOp E) (R m δ:ℝ) (hR:0<R) (hm:0≤m) (hδ:0≤δ)
    (hRδ:1/Real.sqrt R≤δ) (x:E) (hx:‖x‖=1)
    (hsecond:‖(normalizedGramD A R - (m:ℂ) • 1) x‖≤δ) :
    |‖A x‖/Real.sqrt R-m|≤2*δ := by
  let b := ‖A x‖/Real.sqrt R
  let e := ‖normalizedGramD A R x‖
  let c := 1/Real.sqrt R
  have hb : 0≤b := by dsimp [b]; positivity
  have hc : 0≤c := by dsimp [c]; positivity
  have he : 0≤e := norm_nonneg _
  have heq : e^2=b^2+c^2 := by
    unfold e b c
    rw [normalizedGramD_norm_sq A R hR x,hx,div_pow,div_pow,Real.sq_sqrt hR.le]
    ring
  have hbe : b≤e := le_of_sq_le_sq (by nlinarith [sq_nonneg c]) he
  have heb : e≤b+c := le_of_sq_le_sq (by nlinarith [mul_nonneg hb hc]) (by positivity)
  have hrev := abs_norm_sub_norm_le (normalizedGramD A R x) ((m:ℂ) • x)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm,hx,mul_one] at hrev
  have h' : |e-m|≤δ := by
    refine hrev.trans ?_
    simpa only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self] using hsecond
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h').1,(abs_le.mp h').2]

end
end YangEvenCuts
