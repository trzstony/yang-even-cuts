import YangEvenCuts.WickBaseAggregate
import YangEvenCuts.WickBaseOrthogonal
import YangEvenCuts.WickBasePair

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}
local notation "d" => 2*n
attribute [local irreducible] wickFock gradeEmbed twoFormLower wickPhysicalTests WickTestClass

theorem wickBase_creation_apply (b:ℝ) (w:Form d 2) :
    wickFock b (gradeEmbed (wickQuadCreEmbed w))=star (twoFormLower w) := by
  rw [wickQuadratic_decomp,wickQuadCreEmbed_coeff,wickQuadCreEmbed_ann_zero,wickQuadCreEmbed_mix_zero,
    twoFormLower_zero,add_zero,←centeredPhysicalOneBody_apply,map_zero,add_zero]

theorem wickBase_removal_apply (b:ℝ) (w:Form d 2) :
    wickFock b (gradeEmbed (wickQuadAnnEmbed w))=twoFormLower w := by
  rw [wickQuadratic_decomp,wickQuadAnnEmbed_coeff,wickQuadAnnEmbed_cre_zero,wickQuadAnnEmbed_mix_zero,
    twoFormLower_zero,star_zero,zero_add,←centeredPhysicalOneBody_apply,map_zero,add_zero]

theorem wickBase_degree_two (q J m j:ℕ) (hq:1≤q) (b α S μ:ℝ)
    (hα:0<α) (hS₁:(q:ℝ)/4≤S) (hS₂:S≤q/2) (hμ:0≤μ) (hμ₂:μ≤2)
    (hD:4*(q:ℝ)^(1/14:ℝ)/α≤(q:ℝ)^(1/3:ℝ)/100)
    (w₀:Form d 2) (hw:IsUnit w₀)
    (ξ:PlaneFock n) (hξ:WickTestClass q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (v:Form (d+d) 2) :
    ‖wickFock b (gradeEmbed v) ξ‖^2≤
      (2*S*(μ+(q:ℝ)^(-(1/6:ℝ)))+((q:ℝ)^(1/3:ℝ))^2)*‖gradeEmbed v‖^2 := by
  obtain ⟨c,e,u,hv,hp₁,hp₂,hn⟩:=wickQuad_orthogonal_decomp w₀ hw v
  have hpair:=wickBase_pair_leading q J m j hq b α S μ hα hS₁ hS₂ hμ hμ₂ hD w₀ hw ξ hξ
  have hperp:=wickBase_perp_blocks_bound q J m j hq b α S μ hα w₀ ξ hξ u hp₁ hp₂
  have hp : ‖wickFock b (gradeEmbed u) ξ‖≤(q:ℝ)^(1/3:ℝ)*‖gradeEmbed u‖ := by
    apply hperp.trans
    gcongr
    linarith [Real.rpow_nonneg (show 0≤(q:ℝ) by positivity) (1/3:ℝ)]
  let A:=‖star (twoFormLower w₀) ξ‖
  let B:=‖twoFormLower w₀ ξ‖
  let C:ℝ:=(q:ℝ)^(1/3:ℝ)
  have hsum:‖wickFock b (gradeEmbed v) ξ‖≤‖c‖*A+‖e‖*B+‖gradeEmbed u‖*C := by
    rw [hv,gradeEmbed_add,gradeEmbed_add,gradeEmbed_smul,gradeEmbed_smul,map_add,map_add,map_smul,map_smul,
      LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      wickBase_creation_apply,wickBase_removal_apply]
    calc
      _ ≤ (‖c • star (twoFormLower w₀) ξ‖+‖e • twoFormLower w₀ ξ‖)+‖wickFock b (gradeEmbed u) ξ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by rw [norm_smul,norm_smul,mul_comm ‖gradeEmbed u‖ C]; exact add_le_add le_rfl hp
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ:Finset (Fin 3))
    ![‖c‖,‖e‖,‖gradeEmbed u‖] ![A,B,C]
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hCS
  have hCS' : (‖c‖*A+‖e‖*B+‖gradeEmbed u‖*C)^2≤
      (‖c‖^2+‖e‖^2+‖gradeEmbed u‖^2)*(A^2+B^2+C^2) := by
    exact hCS
  calc
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ _ := hCS'
    _ ≤ _ := by rw [←hn,mul_comm]; apply mul_le_mul_of_nonneg_right _ (by positivity); dsimp [A,B,C]; linarith

end
end YangEvenCuts
