import YangEvenCuts.WickNormalBlock

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def normalComponent {h k:ℕ} (f:DetIndex d h×DetIndex d k→ℂ) : WickOp d :=
  ∑ P:DetIndex d h×DetIndex d k, f P • normalBlockOp P.1.val P.2.val

theorem normalComponent_inner (h k n m:ℕ) (f:DetIndex d h×DetIndex d k→ℂ)
    (η ξ:Reused.Fk (Fin d)) (hη:FockDegreeLE n η) (hξ:FockDegreeLE m ξ) :
    ‖Inner.inner ℂ η (normalComponent f ξ)‖ ≤
      Real.sqrt (∑ P,‖f P‖^2) * Real.sqrt ((n.choose h:ℝ)*(m.choose k:ℝ)) * ‖η‖*‖ξ‖ := by
  classical
  let F:=fun P:DetIndex d h×DetIndex d k=>‖f P‖
  let G:=fun P:DetIndex d h×DetIndex d k=>
    ‖physicalOrderedAnn P.1.val.sort η‖*‖physicalOrderedAnn P.2.val.sort ξ‖
  have hG :(∑ P,G P^2)≤((n.choose h:ℝ)*‖η‖^2)*((m.choose k:ℝ)*‖ξ‖^2):=by
    simp only [G,mul_pow,Fintype.sum_prod_type,←Finset.mul_sum,←Finset.sum_mul]
    exact mul_le_mul (physicalAnn_band_mass h n η hη) (physicalAnn_band_mass k m ξ hξ)
      (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
  have hcost:(∑ P,F P*G P)≤
      Real.sqrt (∑ P,‖f P‖^2)*Real.sqrt ((n.choose h:ℝ)*(m.choose k:ℝ))*‖η‖*‖ξ‖:=by
    have hN:0≤Real.sqrt (∑ P,‖f P‖^2)*Real.sqrt ((n.choose h:ℝ)*(m.choose k:ℝ))*‖η‖*‖ξ‖:=by positivity
    apply le_of_sq_le_sq _ hN
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (∑ P,F P^2)*(∑ P,G P^2):=hcs
      _ ≤ (∑ P,F P^2)*(((n.choose h:ℝ)*‖η‖^2)*((m.choose k:ℝ)*‖ξ‖^2)):=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by simp only [F]; ring
  calc
    _ ≤ ∑ P,F P*G P := by
      rw [normalComponent,LinearMap.sum_apply,inner_sum]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro P _
      rw [LinearMap.smul_apply,inner_smul_right,norm_mul,normalBlock_inner]
      unfold F G
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [←physicalOrderedAnn_reverse_norm P.2.val ξ]
      exact norm_inner_le_norm _ _
    _ ≤ _ := hcost

theorem normalComponent_band (h k n:ℕ) (f:DetIndex d h×DetIndex d k→ℂ)
    (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE n ξ)
    (hout:FockDegreeLE (n+h) (normalComponent f ξ)) :
    ‖normalComponent f ξ‖≤Real.sqrt (∑ P,‖f P‖^2) *
      Real.sqrt (((n+h).choose h:ℝ)*(n.choose k:ℝ))*‖ξ‖ := by
  let η:=normalComponent f ξ
  have hh:=normalComponent_inner h k (n+h) n f η ξ hout hξ
  change ‖Inner.inner ℂ η η‖≤_ at hh
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg η)] at hh
  by_cases hz:‖η‖=0
  · rw [show ‖normalComponent f ξ‖=0 from hz]
    positivity
  · have hp:0<‖η‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hh]

end
end YangEvenCuts
