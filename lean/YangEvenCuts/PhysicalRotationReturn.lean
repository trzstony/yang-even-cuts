import YangEvenCuts.PhysicalRotationGauge
import YangEvenCuts.RotationParticleGram

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem gauge_conj_mul (A B:CopyOp (Fin d)) :
    (gaugeIdentify d).conj (A*B)=(gaugeIdentify d).conj A*(gaugeIdentify d).conj B := by
  ext x
  simp [mul_apply_eq_comp]

theorem physicalRotation_commute (w:Fin d→ℝ) (i j:Fin d) (hne:i≠j) :
    Commute (generalRotation (physicalTransfer i) (w i/dilationG (w i)) (dilationG (w i))⁻¹)
      (generalRotation (physicalTransfer j) (w j/dilationG (w j)) (dilationG (w j))⁻¹) := by
  rw [← physicalLocalRotation_conj,← physicalLocalRotation_conj]
  unfold Commute SemiconjBy
  rw [← gauge_conj_mul,← gauge_conj_mul]
  apply congrArg (fun A:CopyOp (Fin d)=>(gaugeIdentify d).conj A)
  exact (generalRotation_commute _ _ (copyTransfer_comm i j hne) (copyTransfer_mixed_comm i j hne)
    (copyTransfer_mixed_comm j i hne.symm).symm
    (by unfold Commute SemiconjBy; have h:=congrArg star (copyTransfer_comm j i hne.symm).eq; simpa only [star_mul] using h)
    _ _ _ _).eq

/-- Actual spatial exterior rotation, as a commuting product of rotations
of the two orbitals in each plane of the doubled exterior algebra. -/
noncomputable def physicalRotationWeighted (w:Fin d→ℝ) (s:Finset (Fin d)) :
    Reused.Fk (Fin (d+d))→ₗ[ℂ] Reused.Fk (Fin (d+d)) :=
  s.noncommProd (fun i=>generalRotation (physicalTransfer i) (w i/dilationG (w i)) (dilationG (w i))⁻¹)
    (fun i hi j hj hne=>physicalRotation_commute w i j hne)

set_option backward.isDefEq.respectTransparency false in
theorem physicalRotationWeighted_conj (w:Fin d→ℝ) (s:Finset (Fin d)) :
    (gaugeIdentify d).conj (exchangeRotationWeighted w s)=physicalRotationWeighted w s := by
  induction s using Finset.induction_on with
  | empty => rw [exchangeRotationWeighted,physicalRotationWeighted,Finset.noncommProd_empty,Finset.noncommProd_empty]; ext x; simp
  | insert i s hi ih =>
    rw [exchangeRotationWeighted,physicalRotationWeighted,Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi,gauge_conj_mul,physicalLocalRotation_conj]
    exact congrArg (fun A=>generalRotation (physicalTransfer i) (w i/dilationG (w i)) (dilationG (w i))⁻¹*A) ih

theorem gaugeIdentify_homogeneous {p:ℕ} (f g:Form d p) :
    gaugeIdentify d (tensorVec (gradeEmbed f) (gradeEmbed g))=
      rotationGaugePhase p • blockTensor (gradeEmbed f) (gradeEmbed g) := by
  ext U
  rw [← blockUnion_split U,gaugeIdentify_apply,PiLp.smul_apply,blockTensor_apply]
  change rotationGaugePhase (blockLeft U).card*
    (gradeEmbed f (blockLeft U)*gradeEmbed g (blockRight U))=
      rotationGaugePhase p*(gradeEmbed f (blockLeft U)*gradeEmbed g (blockRight U))
  by_cases h:(blockLeft U).card=p
  · rw [h]
  · simp [gradeEmbed_at,h]

theorem physicalRotationWeighted_return {p:ℕ} (w:Fin d→ℝ) (f:Form d p) :
    ⟪blockTensor (gradeEmbed f) (gradeEmbed f),
      physicalRotationWeighted w Finset.univ (blockTensor (gradeEmbed f) (gradeEmbed f))⟫_ℂ=
    ⟪tensorVec (gradeEmbed f) (gradeEmbed f),
      exchangeRotationWeighted w Finset.univ (tensorVec (gradeEmbed f) (gradeEmbed f))⟫_ℂ := by
  let X:=tensorVec (gradeEmbed f) (gradeEmbed f)
  let Y:=blockTensor (gradeEmbed f) (gradeEmbed f)
  have he:gaugeIdentify d X=rotationGaugePhase p • Y:=gaugeIdentify_homogeneous f f
  calc
    _ = ⟪rotationGaugePhase p • Y,
      physicalRotationWeighted w Finset.univ (rotationGaugePhase p • Y)⟫_ℂ := by
        rw [map_smul,inner_smul_left,inner_smul_right,show (starRingEnd ℂ) (rotationGaugePhase p)=rotationGaugePhase p from rotationGaugePhase_star _,← mul_assoc,rotationGaugePhase_sq,one_mul]
    _ = _ := by
      rw [← he,← physicalRotationWeighted_conj]
      simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,gaugeIdentify_inner]
      rfl

theorem physicalRotationReturn_constant_polynomial {p:ℕ} (u:ℝ) (f:Form d p) :
    (⟪blockTensor (gradeEmbed f) (gradeEmbed f),
      physicalRotationWeighted (fun _=>u) Finset.univ (blockTensor (gradeEmbed f) (gradeEmbed f))⟫_ℂ).re =
      ∑ a ∈ Finset.range (p+1),
        (u/dilationG u)^(2*(p-a))*((dilationG u)⁻¹)^(2*a)*contractionSectorPurity f a := by
  rw [physicalRotationWeighted_return,rotationReturn_constant_polynomial]

end
end YangEvenCuts
