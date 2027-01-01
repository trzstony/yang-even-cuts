import YangEvenCuts.WickExactCost

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickPartner_partialContract_sign {h a:ℕ} (I:DetIndex (d+d) h) (v:Form (d+d) (h+a)) :
    ∃ σ:ℂ, (σ=1∨σ= -1) ∧
      wickOrderedAnn (I.val.sort.map (wickPartner d)) (gradeEmbed v) =
        gradeEmbed (σ • partialContract v (wickPartnerDet d h I)) := by
  obtain ⟨σ,hs,he⟩:=wickOrderedAnn_perm_sign _ _ (wickPartner_sorted_perm I.val)
  refine ⟨σ,hs,?_⟩
  rw [he,LinearMap.smul_apply]
  have hf : I.val.map (wickPartnerEquiv d).toEmbedding = (wickPartnerDet d h I).val := rfl
  rw [hf,wickOrderedAnn_partialContract (wickPartnerDet d h I) v,gradeEmbed_smul]

theorem wickOrderedAnn_excess_zero {a:ℕ} (I:Finset (WickLabel d)) (v:Form (d+d) a) (hi:a<I.card) :
    wickOrderedAnn I.sort (gradeEmbed v)=0 := by
  ext J
  rw [wickOrderedAnn_delta_coeff]
  by_cases hd:Disjoint I J
  · rw [if_pos hd,gradeEmbed_support _ _ (by rw [Finset.card_union_of_disjoint hd]; omega),mul_zero]
    rfl
  · rw [if_neg hd]
    rfl

end
end YangEvenCuts
