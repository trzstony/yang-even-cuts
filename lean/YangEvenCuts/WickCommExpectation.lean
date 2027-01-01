import YangEvenCuts.WickExpectationProduct

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d a J:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickSwapWord_expect_bound (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ha:a≤2*J) (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J k*‖gradeEmbed w‖)
    (x:WickLossIndex d a a) :
    ‖wickExpectation ξ (wickBoundedWord b (wickSwapWord B hB hJ ha ha v u x))‖≤1 := by
  let I:=(wickLossIndex_pair x).1
  let K:=(wickLossIndex_pair x).2
  have hx:=wickLossIndex_bounds x
  have ht:I.card+K.card=x.1.val:=wickLossIndex_total x
  have hk:a-(I.card+K.card)<a:=by omega
  have hkJ:a-(I.card+K.card)≤2*J:=by omega
  let l:=wickResidualLetter B hB hJ hkJ (wickDoubleLeftCoeff v I K)
  let r:=wickResidualLetter B hB hJ hkJ (wickDoubleRightCoeff u I K)
  have hleft:‖star (wickFock b (gradeEmbed l.coeff)) ξ‖≤1:=
    wickResidualLetter_adjoint_contract b B hB hJ (L:=a-1) (by omega) hkJ ξ _ (fun k hk=>hprev k (by omega))
  have hright:‖wickFock b (gradeEmbed r.coeff) ξ‖≤1:=
    wickResidualLetter_contract b B hB hJ hkJ _ ξ (hprev _ hk)
  change ‖wickExpectation ξ (wickFock b (gradeEmbed l.coeff)*(wickFock b (gradeEmbed r.coeff)*1))‖≤1
  rw [mul_one]
  exact (wickExpectation_product ξ _ _).trans (by simpa using mul_le_mul hleft hright (norm_nonneg _) (by norm_num : (0:ℝ)≤1))

theorem wickComm_expect_normalized {q:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1)
    (ha:a≤2*wickJ q) (he:Even a) (ξ:Reused.Fk (Fin d))
    (v u:Form (d+d) a) (hv:‖gradeEmbed v‖≤1) (hu:‖gradeEmbed u‖≤1)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ q) k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (((wickT B (wickJ q) a:ℂ)⁻¹)^2 •
      (wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)-wickFock b (gradeEmbed u)*wickFock b (gradeEmbed v)))‖≤
      (q:ℝ)^(-(2/5:ℝ)) := by
  let J:=wickJ q
  let hJ:1≤J:=(wickStableNumeric hq hlarge).1
  have hcomm:=wickPreceding_swap_expansion b B hB hJ ha ha he v u hv hu
  rw [wickPrecedingLetter_apply,wickPrecedingLetter_apply] at hcomm
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_two,←smul_sub] at hcomm
  change ‖wickExpectation ξ ((((wickT B J a:ℝ):ℂ)⁻¹)^2 • _)‖≤_
  rw [hcomm,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ x:WickLossIndex d a a ⊕ WickLossIndex d a a,‖wickCommWeight b B J v u x‖:=by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul]
      have h:‖wickExpectation ξ (wickBoundedWord b (wickCommWord B hB hJ ha ha v u x))‖≤1:=by
        cases x with
        | inl x=>exact wickSwapWord_expect_bound b B hB hJ ha ξ v u hprev x
        | inr x=>exact wickSwapWord_expect_bound b B hB hJ ha ξ u v hprev x
      exact mul_le_of_le_one_right (norm_nonneg _) h
    _ ≤ _:=wickCommWeight_bound hq hlarge b B hBq hb hb' ha ha he v u hv hu

end
end YangEvenCuts
