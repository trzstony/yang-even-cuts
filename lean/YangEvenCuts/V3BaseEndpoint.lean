import YangEvenCuts.V3BaseScale
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n:ℕ}
local notation "d" => 2*n
attribute [local irreducible] wickFock gradeEmbed twoFormLower wickPhysicalTests V3TestClass
theorem v3Base_degree_two (p q J m j:ℕ) (hp:1≤p) (hq:1≤q) (b α S μ:ℝ)
    (hα:0<α) (hS₁:(q:ℝ)/4≤S) (hS₂:S≤q/2) (hμ:0≤μ) (hμ₂:μ≤2)
    (hD:4*(p:ℝ)^(1/14:ℝ)/α≤v3BaseError p q/100)
    (w₀:Form d 2) (hw:IsUnit w₀)
    (ξ:PlaneFock n) (hξ:V3TestClass p q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (v:Form (d+d) 2) :
    ‖wickFock b (gradeEmbed v) ξ‖^2≤
      (2*S*(μ+(p:ℝ)^(-(1/6:ℝ)))+(v3BaseError p q)^2)*‖gradeEmbed v‖^2 := by
  obtain ⟨c,e,u,hv,hp₁,hp₂,hn⟩:=wickQuad_orthogonal_decomp w₀ hw v
  have hpair:=v3Base_pair_leading p q J m j hp hq b α S μ hα hS₁ hS₂ hμ hμ₂ hD w₀ hw ξ hξ
  have hperp:=v3Base_perp_blocks_bound p q J m j hp b α S μ hα w₀ ξ hξ u hp₁ hp₂
  have hp : ‖wickFock b (gradeEmbed u) ξ‖≤v3BaseError p q*‖gradeEmbed u‖ := by
    apply hperp.trans
    gcongr
    linarith [v3BaseError_nonneg p q (by positivity)]
  let A:=‖star (twoFormLower w₀) ξ‖
  let B:=‖twoFormLower w₀ ξ‖
  let C:ℝ:=v3BaseError p q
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
theorem v3Base_degree_two_tau {n:ℕ} (p q J m j:ℕ) (hp:(2:ℝ)^100≤p) (hq:1≤q)
    (b α S μ:ℝ) (hα:0<α) (hS₁:(q:ℝ)/4≤S) (hS₂:S≤q/2)
    (hμ:0≤μ) (hμ₂:μ≤2)
    (hD:4*(p:ℝ)^(1/14:ℝ)/α≤v3BaseError p q/100)
    (w₀:Form (2*n) 2) (hw:IsUnit w₀)
    (ξ:PlaneFock n) (hξ:V3TestClass p q J m j (wickPhysicalTests b α S μ w₀) ξ)
    (v:Form (2*n+2*n) 2) :
    ‖wickFock b (gradeEmbed v) ξ‖≤Real.sqrt (2*S*wickTau p μ)*‖gradeEmbed v‖ := by
  have hp1:1≤p:=by exact_mod_cast ((by norm_num : (1:ℝ)≤2^100).trans hp)
  have h:=v3Base_degree_two p q J m j hp1 hq b α S μ hα hS₁ hS₂ hμ hμ₂ hD w₀ hw ξ hξ v
  have hS:0≤S:=by linarith [show 0≤(q:ℝ) by positivity]
  have ht:0≤wickTau p μ:=by unfold wickTau; exact add_nonneg ((by norm_num : (0:ℝ)≤1/2).trans (le_max_left _ _)) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right (v3Base_slack p q S μ hp (by exact_mod_cast hq) hS₁) (by positivity))


end YangEvenCuts
