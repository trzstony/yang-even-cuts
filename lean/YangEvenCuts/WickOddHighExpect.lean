import YangEvenCuts.WickOddHighIndex
import YangEvenCuts.WickExpectationProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {d a J:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickDoubleTerm_expect_bound (b B:ℝ) (hB:0<B) (hJ:1≤J) {L:ℕ}
    (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a) (I K:Finset (WickLabel d))
    (hIK:I.card+K.card≤a) (hk:a-(I.card+K.card)≤L)
    (hprev:∀ k≤L,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K)‖≤
      (wickT B J (a-(I.card+K.card)))^2*(‖wickClosedWeight 1 b a I*wickClosedWeight (-1) b (a-I.card) K‖*
      ‖wickLeftResidual K (wickLeftResidual I (gradeEmbed v))‖*‖wickRightResidual K (wickRightResidual I (gradeEmbed u))‖) := by
  have hx:=wickDoubleLeft_grade v I K hIK
  have hy:=wickDoubleRight_grade u I K hIK
  unfold wickDoubleTerm
  rw [←hx,←hy,map_smul,smul_eq_mul,norm_mul]
  calc
    _ ≤ ‖wickClosedWeight 1 b a I*wickClosedWeight (-1) b (a-I.card) K‖*
      (wickT B J (a-(I.card+K.card))*wickT B J (a-(I.card+K.card))*
        ‖gradeEmbed (wickDoubleLeftCoeff v I K)‖*‖gradeEmbed (wickDoubleRightCoeff u I K)‖):=
      mul_le_mul_of_nonneg_left (wickPrev_product_expect b B hk hk ξ _ _ hprev hB hJ) (norm_nonneg _)
    _ = _:=by ring

theorem wickDoubleHigh_expect_bound (b B:ℝ) (hB:0<B) (hJ:1≤J)
    (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (∑ I∈(Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)),∑ K:Finset (WickLabel d),
      wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K)‖≤
      ∑ h∈Finset.Icc 1 a,(wickT B J (a-h))^2*(∑ l∈(Finset.Icc 1 h).filter (fun l=>2≤l),
        wickDoubleCost b a l (h-l) (gradeEmbed v) (gradeEmbed u)) := by
  rw [wickDoubleTerm_high_sum,map_sum]
  apply (norm_sum_le _ _).trans
  have hh:Finset.Icc 1 (min a a)=Finset.Icc 1 a:=by rw [min_self]
  rw [Fintype.sum_sigma,←hh,←Finset.sum_coe_sort (Finset.Icc 1 (min a a))]
  apply Finset.sum_le_sum
  intro h hh
  have hmem:=Finset.mem_Icc.mp h.property
  rw [Fintype.sum_sigma,Finset.mul_sum,Finset.sum_filter,←Finset.sum_coe_sort (Finset.Icc 1 h.val)]
  apply Finset.sum_le_sum
  intro l _
  have hl:=Finset.mem_Icc.mp l.property
  by_cases hl2:2≤l.val
  · rw [if_pos hl2,wickDoubleCost_eq,Finset.mul_sum,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro I _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K _
    have hIK:I.val.card+K.val.card=h.val:=by rw [I.property,K.property]; omega
    have hx:2≤(wickLossIndex_pair (show WickLossIndex d a a from ⟨h,l,I,K⟩)).1.card:=by change 2≤I.val.card; rw [I.property]; exact hl2
    rw [if_pos hx]
    have H:=wickDoubleTerm_expect_bound b B hB hJ ξ v u I.val K.val (by omega : I.val.card+K.val.card≤a)
      (L:=a-1) (by omega) (fun k hk=>hprev k (by omega))
    rw [hIK] at H
    exact H
  · rw [if_neg hl2]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro p _
    have hx:¬2≤(wickLossIndex_pair (show WickLossIndex d a a from ⟨h,l,p⟩)).1.card:=by change ¬2≤p.1.val.card; rw [p.1.property]; exact hl2
    rw [if_neg hx,map_zero,norm_zero]

end
end YangEvenCuts
