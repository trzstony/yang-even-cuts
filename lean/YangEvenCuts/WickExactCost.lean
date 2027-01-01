import YangEvenCuts.WickAnnPermutation
import YangEvenCuts.WickRegroup

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickOrderedAnn_contract_norm {h a:ℕ} (I:DetIndex (d+d) h) (v:Form (d+d) (h+a)) :
    ‖wickOrderedAnn I.val.sort (gradeEmbed v)‖=contractionLength v I := by
  rw [wickOrderedAnn_partialContract,contractionLength,←gradeEmbed_norm,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem wickClosedWeight_norm (s:ℂ) (hs:‖s‖=1) (b:ℝ) (a:ℕ) (I:Finset (WickLabel d)) :
    ‖wickClosedWeight s b a I‖=‖∏ t∈I,wickD b t (wickPartner d t)‖ := by
  rw [wickClosedWeight,wickDeleteWeight_finset b _ (Finset.sort_nodup _ _)]
  have he:(I.sort (·≤·)).toFinset=I:=by ext t; simp
  rw [he]
  simp [norm_mul,norm_pow,hs]

theorem wickActualCost (s:ℂ) (hs:‖s‖=1) (b:ℝ) (hb:0≤b) (hb':b≤1) {h a c:ℕ}
    (v:Form (d+d) (h+a)) (u:Form (d+d) (h+c)) :
    (∑ I:DetIndex (d+d) h,‖wickClosedWeight s b (h+a) I.val‖ *
        ‖wickOrderedAnn I.val.sort (gradeEmbed v)‖ *
        ‖wickOrderedAnn (I.val.sort.map (wickPartner d)) (gradeEmbed u)‖) ≤
      Real.sqrt (((h+a).choose h:ℝ)*((h+c).choose h:ℝ))*Real.sqrt (normSq v)*Real.sqrt (normSq u) := by
  simp only [wickClosedWeight_norm s hs,wickOrderedAnn_contract_norm,wickPartner_partialContract_norm]
  exact wickWeighted_cost b hb hb' v u

end
end YangEvenCuts
