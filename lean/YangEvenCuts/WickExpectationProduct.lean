import YangEvenCuts.WickSwapEndpoint

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 800000

noncomputable def wickExpectation (ξ:Reused.Fk (Fin d)) : WickOp d →ₗ[ℂ] ℂ where
  toFun A:=Inner.inner ℂ ξ (A ξ)
  map_add' A B:=by rw [LinearMap.add_apply,inner_add_right]
  map_smul' c A:=by rw [LinearMap.smul_apply,inner_smul_right]; rfl

theorem wickExpectation_product (ξ:Reused.Fk (Fin d)) (A C:WickOp d) :
    ‖wickExpectation ξ (A*C)‖≤‖star A ξ‖*‖C ξ‖ := by
  change ‖Inner.inner ℂ ξ ((A*C) ξ)‖≤_
  rw [mul_apply_eq_comp,←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint]
  exact norm_inner_le_norm _ _

theorem wickExpectation_star_self (ξ:Reused.Fk (Fin d)) (A:WickOp d) :
    (wickExpectation ξ (star A*A)).re=‖A ξ‖^2 := by
  change (Inner.inner ℂ ξ ((star A*A) ξ)).re=_
  rw [mul_apply_eq_comp,←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint,star_star]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem wickExpectation_self_star (ξ:Reused.Fk (Fin d)) (A:WickOp d) :
    (wickExpectation ξ (A*star A)).re=‖star A ξ‖^2 := by
  simpa only [star_star] using wickExpectation_star_self ξ (star A)

theorem wickPrev_adjoint_bound (b B:ℝ) {J k L:ℕ} (hk:k≤L)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) k)
    (hprev:∀ a≤L,∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J a*‖gradeEmbed w‖) :
    ‖star (wickFock b (gradeEmbed v)) ξ‖≤wickT B J k*‖gradeEmbed v‖ := by
  obtain ⟨w,hw⟩:=wickSharp_grade v
  rw [←wickSharp_map,hw]
  have h:=hprev k hk w
  have hn:‖gradeEmbed w‖=‖gradeEmbed v‖:=by rw [←hw,wickSharp_norm]
  rw [hn] at h
  exact h

theorem wickPrev_product_expect (b B:ℝ) {J k l L:ℕ} (hk:k≤L) (hl:l≤L)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) k) (u:Form (d+d) l)
    (hprev:∀ a≤L,∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J a*‖gradeEmbed w‖)
    (hB:0<B) (hJ:1≤J) :
    ‖wickExpectation ξ (wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u))‖≤
    wickT B J k*wickT B J l*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  apply (wickExpectation_product ξ _ _).trans
  calc
    _ ≤ (wickT B J k*‖gradeEmbed v‖)*(wickT B J l*‖gradeEmbed u‖) := by
      exact mul_le_mul (wickPrev_adjoint_bound b B hk ξ v hprev) (hprev l hl u) (norm_nonneg _) (by positivity [wickT_pos hB hJ k])
    _ = _:=by ring

theorem wickResidualLetter_adjoint_contract (b B:ℝ) {J k L:ℕ} (hB:(J:ℝ)≤B) (hJ:1≤J)
    (hk:k≤L) (hkJ:k≤2*J) (ξ:Reused.Fk (Fin d)) (v:Form (d+d) k)
    (hprev:∀ a≤L,∀ w:Form (d+d) a,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J a*‖gradeEmbed w‖) :
    ‖star (wickFock b (gradeEmbed (wickResidualLetter B hB hJ hkJ v).coeff)) ξ‖≤1 := by
  change ‖star (wickFock b (gradeEmbed (wickPrecedingLetter B hB hJ hkJ (wickUnitCoeff v) (wickUnitCoeff_norm v)).coeff)) ξ‖≤1
  rw [wickPrecedingLetter_apply,star_smul]
  simp only [LinearMap.smul_apply,norm_smul,norm_star,norm_inv,Complex.norm_real]
  have hT:0<wickT B J k:=by linarith [wickT_ge_one hB hJ hkJ]
  rw [Real.norm_eq_abs,abs_of_nonneg hT.le]
  calc
    _ ≤ (wickT B J k)⁻¹*(wickT B J k*‖gradeEmbed (wickUnitCoeff v)‖):=
      mul_le_mul_of_nonneg_left (wickPrev_adjoint_bound b B hk ξ _ hprev) (inv_nonneg.mpr hT.le)
    _ = ‖gradeEmbed (wickUnitCoeff v)‖:=by rw [←mul_assoc,inv_mul_cancel₀ hT.ne',one_mul]
    _ ≤ 1:=wickUnitCoeff_norm v

end
end YangEvenCuts
