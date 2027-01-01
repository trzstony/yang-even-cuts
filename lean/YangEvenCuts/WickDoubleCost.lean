import YangEvenCuts.WickGradeLoss
import YangEvenCuts.WickCommutatorFirst

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

/-- Actual residual exterior coefficient vectors, in their ordered label
lists. They are not separately normalized. -/
noncomputable def wickLeftResidual (I:Finset (WickLabel d)) (v:Reused.Fk (WickLabel d)) :=
  wickOrderedAnn I.sort v
noncomputable def wickRightResidual (I:Finset (WickLabel d)) (v:Reused.Fk (WickLabel d)) :=
  wickOrderedAnn (I.sort.map (wickPartner d)) v

noncomputable def wickLossCost (s:ℂ) (b:ℝ) (a h:ℕ) (v u:Reused.Fk (WickLabel d)) : ℝ :=
  ∑ I:DetIndex (d+d) h, ‖wickClosedWeight s b a I.val‖ *
    ‖wickLeftResidual I.val v‖ * ‖wickRightResidual I.val u‖

theorem wickLossCost_cap (s:ℂ) (hs:‖s‖=1) (b:ℝ) (hb:0≤b) (hb':b≤1) {a c h J:ℕ}
    (v:Form (d+d) a) (u:Form (d+d) c) (ha:a≤2*J) (hc:c≤2*J) :
    wickLossCost s b a h (gradeEmbed v) (gradeEmbed u) ≤
      (2*(J:ℝ))^h*‖gradeEmbed v‖*‖gradeEmbed u‖ :=
  wickActualCost_grade_cap s hs b hb hb' v u ha hc

theorem wickLossCost_zero_left (s:ℂ) (b:ℝ) (a h:ℕ) (u:Reused.Fk (WickLabel d)) :
    wickLossCost s b a h 0 u=0 := by
  simp [wickLossCost,wickLeftResidual]

theorem wickLossCost_zero_right (s:ℂ) (b:ℝ) (a h:ℕ) (v:Reused.Fk (WickLabel d)) :
    wickLossCost s b a h v 0=0 := by
  simp [wickLossCost,wickRightResidual]

theorem wickLossCost_second_cap (b:ℝ) (hb:0≤b) (hb':b≤1) {a c J k:ℕ}
    (I:Finset (WickLabel d)) (v:Form (d+d) a) (u:Form (d+d) c)
    (ha:a≤2*J) (hc:c≤2*J) :
    wickLossCost (-1) b (a-I.card) k (wickLeftResidual I (gradeEmbed v)) (wickRightResidual I (gradeEmbed u)) ≤
      (2*(J:ℝ))^k * ‖wickLeftResidual I (gradeEmbed v)‖ * ‖wickRightResidual I (gradeEmbed u)‖ := by
  by_cases h₁:I.card≤a
  · by_cases h₂:I.card≤c
    · obtain ⟨v',hv⟩:=wickOrderedAnn_grade I v h₁
      obtain ⟨u',hu⟩:=wickPartner_grade I u h₂
      have hv':wickLeftResidual I (gradeEmbed v)=gradeEmbed v':=hv
      have hu':wickRightResidual I (gradeEmbed u)=gradeEmbed u':=hu
      rw [hv',hu']
      exact wickLossCost_cap (-1) (by norm_num) b hb hb' v' u' (by omega) (by omega)
    · have hz:wickRightResidual I (gradeEmbed u)=0:=wickPartner_excess_zero I u (by omega)
      rw [hz,wickLossCost_zero_right,norm_zero,mul_zero]
  · have hz:wickLeftResidual I (gradeEmbed v)=0:=wickOrderedAnn_excess_zero I v (by omega)
    rw [hz,wickLossCost_zero_left,norm_zero,mul_zero,zero_mul]

noncomputable def wickDoubleCost (b:ℝ) (a l k:ℕ) (v u:Reused.Fk (WickLabel d)) : ℝ :=
  ∑ I:DetIndex (d+d) l,‖wickClosedWeight 1 b a I.val‖ *
    wickLossCost (-1) b (a-l) k (wickLeftResidual I.val v) (wickRightResidual I.val u)

theorem wickDoubleCost_cap (b:ℝ) (hb:0≤b) (hb':b≤1) {a c J l k:ℕ}
    (v:Form (d+d) a) (u:Form (d+d) c) (ha:a≤2*J) (hc:c≤2*J) :
    wickDoubleCost b a l k (gradeEmbed v) (gradeEmbed u) ≤
      (2*(J:ℝ))^(l+k)*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  calc
    _ ≤ (2*(J:ℝ))^k * wickLossCost 1 b a l (gradeEmbed v) (gradeEmbed u) := by
      rw [wickDoubleCost,wickLossCost,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro I _
      have hh:=wickLossCost_second_cap b hb hb' I.val v u ha hc (k:=k)
      rw [I.property] at hh
      calc
        _ ≤ ‖wickClosedWeight 1 b a I.val‖ *
            ((2*(J:ℝ))^k*‖wickLeftResidual I.val (gradeEmbed v)‖*‖wickRightResidual I.val (gradeEmbed u)‖) :=
          mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _ = _ := by ring
    _ ≤ (2*(J:ℝ))^k*((2*(J:ℝ))^l*‖gradeEmbed v‖*‖gradeEmbed u‖) :=
      mul_le_mul_of_nonneg_left (wickLossCost_cap 1 (by norm_num) b hb hb' v u ha hc) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem wickDoubleCost_total (b:ℝ) (hb:0≤b) (hb':b≤1) {a c J h:ℕ}
    (v:Form (d+d) a) (u:Form (d+d) c) (ha:a≤2*J) (hc:c≤2*J) :
    (∑ l∈Finset.range (h+1),wickDoubleCost b a l (h-l) (gradeEmbed v) (gradeEmbed u)) ≤
      (8*(J:ℝ))^h*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  calc
    _ ≤ ∑ l∈Finset.range (h+1),(2*(J:ℝ))^l*(2*(J:ℝ))^(h-l)*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
      apply Finset.sum_le_sum
      intro l _
      rw [←pow_add]
      exact wickDoubleCost_cap b hb hb' v u ha hc
    _ ≤ _ := by
      rw [←Finset.sum_mul,←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (wickCost_double_bound h J) (norm_nonneg _)) (norm_nonneg _)

end
end YangEvenCuts
