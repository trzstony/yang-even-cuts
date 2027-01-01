import YangEvenCuts.WickDifferential
import YangEvenCuts.WickNormalBound

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def oneBodyCoeff (M:Matrix (Fin d) (Fin d) ℂ) : DetIndex d 1×DetIndex d 1→ℂ :=
  fun P=>M ((singletonEquiv d).symm P.1) ((singletonEquiv d).symm P.2)

theorem physicalOneBody_normalComponent (M:Matrix (Fin d) (Fin d) ℂ) :
    physicalOneBody M=normalComponent (oneBodyCoeff M) := by
  unfold physicalOneBody normalComponent
  calc
    _ = ∑ P:Fin d×Fin d,M P.1 P.2 • (Reused.cre P.1*Reused.ann P.2) :=
      (Fintype.sum_prod_type (fun P:Fin d×Fin d=>M P.1 P.2 • (Reused.cre P.1*Reused.ann P.2))).symm
    _ = _ := by
      apply Fintype.sum_equiv ((singletonEquiv d).prodCongr (singletonEquiv d))
      intro P
      change _ = oneBodyCoeff M (singletonEquiv d P.1,singletonEquiv d P.2) • normalBlockOp ((singletonEquiv d P.1).val) ((singletonEquiv d P.2).val)
      simp only [oneBodyCoeff,Equiv.symm_apply_apply]
      change _ = M P.1 P.2 • normalBlockOp {P.1} {P.2}
      rw [normalBlockOp]
      simp only [Finset.sort_singleton,List.reverse_singleton,physicalOrderedAnn,one_mul,Reused.star_ann]

theorem physicalOneBody_coeff_mass (M:Matrix (Fin d) (Fin d) ℂ) :
    (∑ P,‖oneBodyCoeff M P‖^2)=wickHSsq M := by
  calc
    _ = ∑ P:Fin d×Fin d,‖M P.1 P.2‖^2 :=
      Fintype.sum_equiv ((singletonEquiv d).prodCongr (singletonEquiv d)).symm _ _ (fun P=>rfl)
    _ = _ := Fintype.sum_prod_type (fun P:Fin d×Fin d=>‖M P.1 P.2‖^2)

theorem physicalOneBody_band_norm (M:Matrix (Fin d) (Fin d) ℂ) (a:ℕ) (x:Reused.Fk (Fin d))
    (hx:FockDegreeLE a x) :
    ‖physicalOneBody M x‖≤Real.sqrt (wickHSsq M)*(a+1:ℝ)*‖x‖ := by
  rw [physicalOneBody_normalComponent]
  have hh:=normalComponent_band_bound a (oneBodyCoeff M) x hx
  rw [physicalOneBody_coeff_mass,Nat.choose_one_right,Nat.choose_one_right] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (norm_nonneg _))
  apply Real.sqrt_le_iff.mpr
  push_cast
  exact ⟨by positivity,by nlinarith⟩

theorem physicalOneBody_grade (M:Matrix (Fin d) (Fin d) ℂ) {a:ℕ} (v:Form d a) :
    ∃ u:Form d a,physicalOneBody M (gradeEmbed v)=gradeEmbed u := by
  classical
  by_cases ha:a=0
  · subst a
    have he:gradeEmbed v=v (⟨∅,by simp⟩:DetIndex d 0) • fockDelta ∅:=by
      ext S
      by_cases h:S=∅
      · subst S; simp [gradeEmbed_at,fockDelta_apply,PiLp.smul_apply]
      · rw [gradeEmbed_support _ _ (by simpa using h),PiLp.smul_apply,fockDelta_apply,if_neg h,smul_zero]
    refine ⟨0,?_⟩
    rw [he,gradeEmbed_zero,physicalOneBody,LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [LinearMap.smul_apply,mul_apply_eq_comp,map_smul,fockDelta_ann]
    simp
  · let v':Form d (1+(a-1)):=regrade (by omega) v
    have hv:gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
    let f:Fin d→Fin d→Form d a:=fun i j=>regrade (by omega) (wedge (detBasis (singletonIndex i)) (partialContract v' (singletonIndex j)))
    refine ⟨∑ i,∑ j,M i j • f i j,?_⟩
    rw [physicalOneBody,LinearMap.sum_apply,gradeEmbed_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.sum_apply,gradeEmbed_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.smul_apply,mul_apply_eq_comp,gradeEmbed_smul]
    dsimp only [f]
    rw [gradeEmbed_regrade]
    have hh:=physicalOrderedAnn_partialContract (singletonIndex j) v'
    have he:Reused.ann j (gradeEmbed v')=gradeEmbed (partialContract v' (singletonIndex j)):=by
      simpa [singletonIndex,physicalOrderedAnn] using hh
    rw [hv] at he
    rw [he]
    congr 1
    exact gradeEmbed_creation i _

end
end YangEvenCuts
