import YangEvenCuts.WickPrimitiveEval
import YangEvenCuts.WickBaseLinear
import YangEvenCuts.WickInductionScale

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d q j:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickPrimitive_projection_inner (G:CopyFock (Fin d)) :
    Inner.inner ℂ G (primitiveProjection d j G)=
      ((‖primitiveProjection d j G‖^2:ℝ):ℂ):=by
  let M:=primitiveProjection d j G
  have hm: M∈primitiveSubmodule d j:=Submodule.starProjection_apply_mem _ _
  have hh:=Submodule.starProjection_inner_eq_zero (K:=primitiveSubmodule d j) G M hm
  change Inner.inner ℂ (G-M) M=0 at hh
  rw [inner_sub_left,sub_eq_zero] at hh
  rw [hh,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Primitive projection estimate from the actual homogeneous Wick norm. -/
theorem wickPrimitive_bound (b T:ℝ) (hT:0≤T) (f:Form d q) (hf:‖gradeEmbed f‖=1) (hj:j≤q)
    (hW:∀ v:Form (d+d) (2*j),‖wickFock b (gradeEmbed v) (gradeEmbed f)‖≤T*‖gradeEmbed v‖) :
    ‖primitiveProjection d j (primitiveGramPower f j)‖≤T:=by
  let G:=primitiveGramPower f j
  let M:=primitiveProjection d j G
  obtain ⟨hlev,hC⟩:=primitiveProjection_mem G j
  have hcov:=wickPrimitiveCoeff_covariance b M hlev hC
  have heval:=wickPrimitive_eval f hj M hlev
  have hp:Inner.inner ℂ G M=((‖M‖^2:ℝ):ℂ):=wickPrimitive_projection_inner G
  change Inner.inner ℂ (gradeEmbed f) (wickFock 0 (gaugeIdentify d M) (gradeEmbed f))=_
    at heval
  rw [hp] at heval
  have hn:‖Inner.inner ℂ (gradeEmbed f) (wickFock b (gradeEmbed (wickPrimitiveCoeff M j)) (gradeEmbed f))‖=‖M‖^2:=by
    rw [hcov,heval,norm_mul,norm_mul,rotationGaugePhase_norm,wickReversePhase_norm,one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh:=norm_inner_le_norm (𝕜:=ℂ) (gradeEmbed f) (wickFock b (gradeEmbed (wickPrimitiveCoeff M j)) (gradeEmbed f))
  rw [hn,hf,one_mul] at hh
  have h:=hW (wickPrimitiveCoeff M j)
  rw [wickPrimitiveCoeff_norm M hlev] at h
  have hsq:=hh.trans h
  by_cases hz:‖M‖=0
  · change ‖M‖≤T
    rw [hz]; exact hT
  · change ‖M‖≤T
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    nlinarith only [hsq]

theorem wickPrimitive_bound_power (b B:ℝ) (hB:0<B) (J:ℕ) (hJ:1≤J)
    (f:Form d q) (hf:‖gradeEmbed f‖=1) (hj:j≤q)
    (hW:∀ v:Form (d+d) (2*j),‖wickFock b (gradeEmbed v) (gradeEmbed f)‖≤wickT B J (2*j)*‖gradeEmbed v‖) :
    ‖primitiveProjection d j (primitiveGramPower f j)‖^2≤B^j/(j.factorial:ℝ):=by
  have hp:=wickPrimitive_bound b _ (wickT_pos hB hJ _).le f hf hj hW
  have hh:=pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [wickT_even,wickEvenT,Real.sq_sqrt (by positivity)] at hh
  exact hh

end
end YangEvenCuts
