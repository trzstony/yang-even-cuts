import YangEvenCuts.WickResidualGrade
import YangEvenCuts.WickExactFormula

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickPartner_excess_zero {a:ℕ} (I:Finset (WickLabel d)) (v:Form (d+d) a) (hi:a<I.card) :
    wickOrderedAnn (I.sort.map (wickPartner d)) (gradeEmbed v)=0 := by
  obtain ⟨σ,hs,he⟩:=wickOrderedAnn_perm_sign _ _ (wickPartner_sorted_perm I)
  rw [he,LinearMap.smul_apply,wickOrderedAnn_excess_zero _ _ (by simpa using hi),smul_zero]

theorem wickOrderedAnn_grade {a:ℕ} (I:Finset (WickLabel d)) (v:Form (d+d) a) (hi:I.card≤a) :
    ∃ w:Form (d+d) (a-I.card),wickOrderedAnn I.sort (gradeEmbed v)=gradeEmbed w := by
  let v':Form (d+d) (I.card+(a-I.card)):=regrade (by omega) v
  have hv:gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
  rw [←hv]
  exact ⟨partialContract v' ⟨I,rfl⟩,wickOrderedAnn_partialContract ⟨I,rfl⟩ v'⟩

theorem wickPartner_grade {a:ℕ} (I:Finset (WickLabel d)) (v:Form (d+d) a) (hi:I.card≤a) :
    ∃ w:Form (d+d) (a-I.card),wickOrderedAnn (I.sort.map (wickPartner d)) (gradeEmbed v)=gradeEmbed w := by
  let v':Form (d+d) (I.card+(a-I.card)):=regrade (by omega) v
  have hv:gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
  rw [←hv]
  obtain ⟨σ,hs,he⟩:=wickPartner_partialContract_sign ⟨I,rfl⟩ v'
  exact ⟨σ • partialContract v' (wickPartnerDet d I.card ⟨I,rfl⟩),he⟩

theorem wickActualCost_grade (s:ℂ) (hs:‖s‖=1) (b:ℝ) (hb:0≤b) (hb':b≤1) {h a c:ℕ}
    (v:Form (d+d) a) (u:Form (d+d) c) (ha:h≤a) (hc:h≤c) :
    (∑ I:DetIndex (d+d) h,‖wickClosedWeight s b a I.val‖ *
        ‖wickOrderedAnn I.val.sort (gradeEmbed v)‖ *
        ‖wickOrderedAnn (I.val.sort.map (wickPartner d)) (gradeEmbed u)‖) ≤
      Real.sqrt ((a.choose h:ℝ)*(c.choose h:ℝ))*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  let v':Form (d+d) (h+(a-h)):=regrade (by omega) v
  let u':Form (d+d) (h+(c-h)):=regrade (by omega) u
  have hv:gradeEmbed v'=gradeEmbed v:=gradeEmbed_regrade _ _
  have hu:gradeEmbed u'=gradeEmbed u:=gradeEmbed_regrade _ _
  have hh:=wickActualCost s hs b hb hb' v' u'
  rw [hv,hu,←gradeEmbed_norm,←gradeEmbed_norm,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _),hv,hu,
    show h+(a-h)=a by omega,show h+(c-h)=c by omega] at hh
  exact hh

theorem wickActualCost_grade_cap (s:ℂ) (hs:‖s‖=1) (b:ℝ) (hb:0≤b) (hb':b≤1) {h a c J:ℕ}
    (v:Form (d+d) a) (u:Form (d+d) c) (ha:a≤2*J) (hc:c≤2*J) :
    (∑ I:DetIndex (d+d) h,‖wickClosedWeight s b a I.val‖ *
        ‖wickOrderedAnn I.val.sort (gradeEmbed v)‖ *
        ‖wickOrderedAnn (I.val.sort.map (wickPartner d)) (gradeEmbed u)‖) ≤
      (2*(J:ℝ))^h*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  by_cases h₁:h≤a
  · by_cases h₂:h≤c
    · exact (wickActualCost_grade s hs b hb hb' v u h₁ h₂).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (wickCost_choose_bound h a c J ha hc) (norm_nonneg _)) (norm_nonneg _))
    · have hz:(∑ I:DetIndex (d+d) h,‖wickClosedWeight s b a I.val‖ *
        ‖wickOrderedAnn I.val.sort (gradeEmbed v)‖ *
        ‖wickOrderedAnn (I.val.sort.map (wickPartner d)) (gradeEmbed u)‖)=0:=by
        apply Finset.sum_eq_zero
        intro I _
        rw [wickPartner_excess_zero _ _ (by rw [I.property]; omega),norm_zero,mul_zero]
      rw [hz]; positivity
  · have hz:(∑ I:DetIndex (d+d) h,‖wickClosedWeight s b a I.val‖ *
        ‖wickOrderedAnn I.val.sort (gradeEmbed v)‖ *
        ‖wickOrderedAnn (I.val.sort.map (wickPartner d)) (gradeEmbed u)‖)=0:=by
      apply Finset.sum_eq_zero
      intro I _
      rw [wickOrderedAnn_excess_zero _ _ (by rw [I.property]; omega),norm_zero,mul_zero,zero_mul]
    rw [hz]; positivity

end
end YangEvenCuts
