import YangEvenCuts.WickPhysicalAnnMass

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem physicalSkewLower_band_norm (M:Matrix (Fin d) (Fin d) ℂ) (a:ℕ) (x:Reused.Fk (Fin d))
    (hx:FockDegreeLE a x) :
    ‖physicalSkewLower M x‖≤(1/2:ℝ)*Real.sqrt (wickHSsq M)*(a:ℝ)*‖x‖ := by
  let F := fun P:Fin d×Fin d=>‖M P.1 P.2‖
  let G := fun P:Fin d×Fin d=>‖Reused.ann P.2 (Reused.ann P.1 x)‖
  have hF:(∑ P,F P^2)=wickHSsq M := by simp [F,wickHSsq,Fintype.sum_prod_type]
  have hG:(∑ P,G P^2)≤(a:ℝ)^2*‖x‖^2 := by
    simp only [G,Fintype.sum_prod_type]
    exact physicalAnn_double_band_mass a x hx
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
  have hh:(∑ P,F P*G P)≤Real.sqrt (wickHSsq M)*(a:ℝ)*‖x‖:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by unfold wickHSsq; positivity)]
    calc
      _ ≤ _ := hc
      _ ≤ _ := by rw [hF,mul_assoc]; exact mul_le_mul_of_nonneg_left hG (by unfold wickHSsq; positivity)
  rw [physicalSkewLower,LinearMap.smul_apply,norm_smul,LinearMap.sum_apply]
  have he:‖(1/2:ℂ)‖=(1/2:ℝ):=by norm_num
  rw [he]
  calc
    _ = (1/2:ℝ)*‖∑ P:Fin d×Fin d,M P.1 P.2 • Reused.ann P.2 (Reused.ann P.1 x)‖:=by
      simp only [Fintype.sum_prod_type,LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp]
    _ ≤ (1/2:ℝ)*(∑ P,F P*G P):=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (norm_sum_le _ _).trans (by simp [F,G,norm_smul])
    _ ≤ _:=by
      calc
        _ ≤ (1/2:ℝ)*(Real.sqrt (wickHSsq M)*(a:ℝ)*‖x‖):=mul_le_mul_of_nonneg_left hh (by norm_num)
        _ = _:=by ring

theorem physicalAnn_grade {a:ℕ} (v:Form d a) (i:Fin d) :
    ∃ w:Form d (a-1),Reused.ann i (gradeEmbed v)=gradeEmbed w := by
  by_cases ha:1≤a
  · let v':Form d (1+(a-1)):=regrade (by omega) v
    have hv:gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
    refine ⟨partialContract v' (singletonIndex i),?_⟩
    rw [←hv,←physicalAnn_singleton_order i]
    exact physicalOrderedAnn_partialContract (singletonIndex i) v'
  · refine ⟨0,?_⟩
    rw [gradeEmbed_zero,←physicalAnn_singleton_order i]
    ext S
    rw [physicalOrderedAnn_delta_coeff]
    by_cases hd:Disjoint ({i}:Finset (Fin d)) S
    · rw [if_pos hd,gradeEmbed_support _ _ (by rw [Finset.card_union_of_disjoint hd]; simp; omega),mul_zero]
      rfl
    · rw [if_neg hd]
      rfl

theorem physicalSkewLower_grade (M:Matrix (Fin d) (Fin d) ℂ) {a:ℕ} (v:Form d a) :
    ∃ w:Form d (a-2),physicalSkewLower M (gradeEmbed v)=gradeEmbed w := by
  classical
  have h (i j:Fin d):∃ z:Form d (a-2),Reused.ann j (Reused.ann i (gradeEmbed v))=gradeEmbed z:=by
    obtain ⟨w,hw⟩:=physicalAnn_grade v i
    obtain ⟨z,hz⟩:=physicalAnn_grade w j
    exact ⟨regrade (by omega) z,by rw [hw,hz,gradeEmbed_regrade]⟩
  choose z hz using h
  refine ⟨(1/2:ℂ) • ∑ i,∑ j,M i j • z i j,?_⟩
  simp only [physicalSkewLower,LinearMap.smul_apply,LinearMap.sum_apply,mul_apply_eq_comp,gradeEmbed_smul,gradeEmbed_sum,hz]

end
end YangEvenCuts
