import YangEvenCuts.PhysicalPairCreation

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem dilationG_neg (w:ℝ) : dilationG (-w)=dilationG w := by simp [dilationG]

theorem startingCreationState_norm_neg {k:ℕ} (hk:k≤d) (w:ℝ) (f:Form d k) :
    ‖startingCreationState (-w) f‖^2=‖startingCreationState w f‖^2 := by
  rw [startingCreationState_return hk,startingCreationState_return hk,
    rotationReturn_constant_polynomial,rotationReturn_constant_polynomial,dilationG_neg]
  apply Finset.sum_congr rfl
  intro a ha
  rw [neg_div,neg_pow]
  have he:Even (2*(k-a)):=⟨k-a,by omega⟩
  rw [he.neg_one_pow,one_mul]

theorem gaugeIdentify_homogeneous_conj {p:ℕ} (f:Form d p) :
    gaugeIdentify d (tensorVec (gradeEmbed f) (conjFock (gradeEmbed f)))=
      rotationGaugePhase p • blockTensor (gradeEmbed f) (conjFock (gradeEmbed f)) := by
  have he:conjFock (gradeEmbed f)=gradeEmbed (fun I=>star (f I)):=by
    ext S
    by_cases h:S.card=p <;> simp [conjFock,gradeEmbed_at,h]
  rw [he,gaugeIdentify_homogeneous]

theorem gaugeIdentify_normSq (x:CopyFock (Fin d)) : ‖gaugeIdentify d x‖^2=‖x‖^2 := by
  have h:=congrArg Complex.re (gaugeIdentify_inner x x)
  simpa [inner_self_eq_norm_sq_to_K,Complex.mul_re,pow_two] using h

theorem rotationGaugePhase_norm (k:ℕ) : ‖rotationGaugePhase k‖=1 := by
  have h:=congrArg norm (rotationGaugePhase_sq k)
  rw [norm_mul,norm_one] at h
  nlinarith [norm_nonneg (rotationGaugePhase k)]

/-- The normalized pair-creation state in actual doubled exterior Fock space. -/
noncomputable def physicalStartingState {k:ℕ} (w:ℝ) (f:Form d k) : Reused.Fk (Fin (d+d)) :=
  (((dilationG w)⁻¹:ℝ):ℂ)^(d-k) • IsNilpotent.exp (physicalCreation (fun _=>w))
    (blockTensor (gradeEmbed f) (conjFock (gradeEmbed f)))

theorem physicalStartingState_gauge {k:ℕ} (w:ℝ) (f:Form d k) :
    gaugeIdentify d (startingCreationState (-w) f)=rotationGaugePhase k • physicalStartingState w f := by
  rw [startingCreationState,physicalStartingState,map_smul,dilationG_neg,physicalCreation_exp_conj]
  rw [LinearEquiv.conj_apply_apply]
  have h:=gaugeIdentify_homogeneous_conj f
  have he:(gaugeIdentify d).symm (blockTensor (gradeEmbed f) (conjFock (gradeEmbed f)))=
      rotationGaugePhase k • tensorVec (gradeEmbed f) (conjFock (gradeEmbed f)):=by
    apply (gaugeIdentify d).injective
    rw [LinearEquiv.apply_symm_apply,map_smul,h,smul_smul,rotationGaugePhase_sq,one_smul]
  rw [he,map_smul,map_smul,smul_comm]
  congr 1
  rw [smul_smul,rotationGaugePhase_sq,one_smul]

theorem physicalStartingState_norm {k:ℕ} (hk:k≤d) (w:ℝ) (f:Form d k) :
    ‖physicalStartingState w f‖^2=
      (⟪blockTensor (gradeEmbed f) (gradeEmbed f),
        physicalRotationWeighted (fun _=>w) Finset.univ (blockTensor (gradeEmbed f) (gradeEmbed f))⟫_ℂ).re := by
  have h:=congrArg (fun v=>‖v‖^2) (physicalStartingState_gauge w f)
  rw [gaugeIdentify_normSq,norm_smul,rotationGaugePhase_norm,one_mul,startingCreationState_norm_neg hk] at h
  rw [← h,startingCreationState_return hk,physicalRotationWeighted_return]

end
end YangEvenCuts
