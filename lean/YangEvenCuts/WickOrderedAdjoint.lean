import YangEvenCuts.WickSortedSubset

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem wickOrderedAnn_star (A:List (WickLabel d)) (v:Reused.Fk (WickLabel d)) :
    star (wickOrderedAnn A) v=wedgeFock (wickExteriorWord A) v := by
  induction A with
  | nil => simp [wickOrderedAnn,wickExteriorWord_nil,wedgeFock_vacuum_left]
  | cons a A ih =>
    rw [wickOrderedAnn,star_mul,Reused.star_ann,mul_apply_eq_comp,ih,wickExteriorWord_cons,
      cre_eq_wedgeFock,cre_eq_wedgeFock,wedgeFock_assoc]

theorem fockDelta_inner_left (S:Finset (Fin d)) (v:Reused.Fk (Fin d)) :
    Inner.inner ℂ (fockDelta S) v=v S := by
  classical
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply,fockDelta_apply,mul_ite,Finset.sum_ite_eq]

theorem wedgeFock_delta_delta (I J:Finset (Fin d)) :
    wedgeFock (fockDelta I) (fockDelta J)=
      if Disjoint I J then shuffleSign I J • fockDelta (I∪J) else 0 := by
  classical
  ext S
  rw [wedgeFock_delta_left,fockDelta_apply]
  by_cases hd:Disjoint I J
  · rw [if_pos hd,PiLp.smul_apply,fockDelta_apply,smul_eq_mul]
    by_cases hs:I⊆S
    · rw [if_pos hs]
      by_cases he:S\I=J
      · have hh:S=I∪J:=by rw [←he,Finset.union_sdiff_of_subset hs]
        rw [if_pos he,if_pos hh,he]
      · have hh:S≠I∪J:=fun e=>he (by rw [e,Finset.union_sdiff_cancel_left hd])
        rw [if_neg he,if_neg hh,mul_zero,mul_zero]
    · have hh:S≠I∪J:=fun e=>hs (e.symm ▸ Finset.subset_union_left)
      rw [if_neg hs,if_neg hh,mul_zero]
  · rw [if_neg hd]
    by_cases hs:I⊆S
    · rw [if_pos hs]
      have he:S\I≠J:=fun e=>hd (e ▸ Finset.disjoint_sdiff)
      rw [if_neg he,mul_zero]
      rfl
    · simp [hs]

theorem wickOrderedAnn_delta_coeff (I J:Finset (WickLabel d)) (v:Reused.Fk (WickLabel d)) :
    wickOrderedAnn I.sort v J=if Disjoint I J then shuffleSign I J * v (I∪J) else 0 := by
  classical
  rw [←fockDelta_inner_left J,←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint,
    wickOrderedAnn_star,wickExteriorWord_sorted,wedgeFock_delta_delta]
  by_cases hd:Disjoint I J
  · rw [if_pos hd,if_pos hd,inner_smul_left,fockDelta_inner_left]
    simp [shuffleSign]
  · simp [hd]

theorem wickOrderedAnn_partialContract {h a:ℕ} (I:DetIndex (d+d) h) (v:Form (d+d) (h+a)) :
    wickOrderedAnn I.val.sort (gradeEmbed v)=gradeEmbed (partialContract v I) := by
  classical
  ext J
  rw [wickOrderedAnn_delta_coeff]
  change _ = gradeEmbed (partialContract v I) J
  rw [gradeEmbed_at (partialContract v I) J]
  by_cases hj:J.card=a
  · rw [dif_pos hj]
    unfold partialContract cutCoeff
    by_cases hd:Disjoint I.val J
    · rw [dif_pos (show Disjoint I.val (⟨J,hj⟩:DetIndex (d+d) a).val from hd),if_pos hd]
      rw [gradeEmbed_at,dif_pos (by rw [Finset.card_union_of_disjoint hd,I.property,hj])]
      rfl
    · simp [hd]
  · rw [dif_neg hj]
    by_cases hd:Disjoint I.val J
    · rw [if_pos hd,gradeEmbed_support _ _ (by rw [Finset.card_union_of_disjoint hd,I.property]; omega),mul_zero]
    · rw [if_neg hd]

end
end YangEvenCuts
