import YangEvenCuts.WickOmegaBound
import YangEvenCuts.WickCovarianceIdentity

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickOmega_grade {a:ℕ} (v:Form (d+d) (2+a)) :
    wickOmega d (gradeEmbed v)=gradeEmbed (∑ i:Fin d,partialContract v (omegaPairIndex i)) := by
  rw [wickOmega,LinearMap.sum_apply,gradeEmbed_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [omegaPair_eq_ann,physicalOrderedAnn_partialContract]

theorem wickOmega_grade_excess {a:ℕ} (v:Form (d+d) a) (ha:a<2) :
    wickOmega d (gradeEmbed v)=0 := by
  ext S
  rw [wickOmega,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [omegaPair_eq_ann,physicalOrderedAnn_delta_coeff]
  by_cases hd:Disjoint (omegaPairIndex i).val S
  · rw [if_pos hd,gradeEmbed_support _ _ (by rw [Finset.card_union_of_disjoint hd,(omegaPairIndex i).property]; omega),mul_zero]
  · rw [if_neg hd]

theorem gradeEmbed_degreeLE {a:ℕ} (v:Form (d+d) a) : FockDegreeLE a (gradeEmbed v) :=
  fun S h=>gradeEmbed_support v S (by omega)

theorem wickOmega_grade_bound (b q:ℝ) (hb:0≤b) (hd:b^2*(d:ℝ)≤q)
    {a:ℕ} (v:Form (d+d) a) :
    ‖((-(b:ℂ)) • wickOmega d) (gradeEmbed v)‖≤Real.sqrt (q*(a.choose 2:ℝ))*‖gradeEmbed v‖ :=
  wickOmega_scaled_bound b q a (gradeEmbed v) (gradeEmbed_degreeLE v) hb hd

end
end YangEvenCuts
