import YangEvenCuts.WickQuadraticBlocks

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def onPairSet (w:Form d 2) (S:Finset (Fin d)) : ℂ :=
  if h:S.card=2 then w ⟨S,h⟩ else 0

noncomputable def wickQuadCreEmbed (w:Form d 2) : Form (d+d) 2 :=
  fun I=>onPairSet w (blockLeft I.val)

noncomputable def wickQuadAnnEmbed (w:Form d 2) : Form (d+d) 2 :=
  fun I=>-star (onPairSet w (blockRight I.val))

theorem wickQuadCreEmbed_coeff (w:Form d 2) :
    wickQuadCreCoeff (wickQuadCreEmbed w)=w := by
  ext I
  unfold wickQuadCreCoeff normalCoeff wickQuadCreEmbed
  change onPairSet w (blockLeft (blockUnion I.val ∅))=w I
  rw [blockLeft_union,onPairSet,dif_pos I.property]

theorem wickQuadAnnEmbed_coeff (w:Form d 2) :
    wickQuadAnnCoeff (wickQuadAnnEmbed w)=w := by
  ext I
  unfold wickQuadAnnCoeff normalCoeff wickQuadAnnEmbed
  change -star (-star (onPairSet w (blockRight (blockUnion ∅ I.val))))=w I
  rw [blockRight_union,onPairSet,dif_pos I.property,star_neg,star_star,neg_neg]

theorem wickQuadCreEmbed_ann_zero (w:Form d 2) : wickQuadAnnCoeff (wickQuadCreEmbed w)=0 := by
  ext I
  unfold wickQuadAnnCoeff normalCoeff wickQuadCreEmbed
  change -star (onPairSet w (blockLeft (blockUnion ∅ I.val)))=0
  rw [blockLeft_union,onPairSet,dif_neg (by simp),star_zero,neg_zero]

theorem wickQuadAnnEmbed_cre_zero (w:Form d 2) : wickQuadCreCoeff (wickQuadAnnEmbed w)=0 := by
  ext I
  unfold wickQuadCreCoeff normalCoeff wickQuadAnnEmbed
  change -star (onPairSet w (blockRight (blockUnion I.val ∅)))=0
  rw [blockRight_union,onPairSet,dif_neg (by simp),star_zero,neg_zero]

theorem wickQuadCreEmbed_mix_zero (w:Form d 2) : wickQuadMixCoeff (wickQuadCreEmbed w)=0 := by
  ext i j
  unfold wickQuadMixCoeff normalCoeff wickQuadCreEmbed
  change onPairSet w (blockLeft (blockUnion {i} {j}))=0
  rw [blockLeft_union,onPairSet,dif_neg (by simp)]

theorem wickQuadAnnEmbed_mix_zero (w:Form d 2) : wickQuadMixCoeff (wickQuadAnnEmbed w)=0 := by
  ext i j
  unfold wickQuadMixCoeff normalCoeff wickQuadAnnEmbed
  change -star (onPairSet w (blockRight (blockUnion {i} {j})))=0
  rw [blockRight_union,onPairSet,dif_neg (by simp),star_zero,neg_zero]

theorem wickQuadCreEmbed_inner (w:Form d 2) (v:Form (d+d) 2) :
    inner (wickQuadCreEmbed w) v=inner w (wickQuadCreCoeff v) := by
  classical
  unfold inner wickQuadCreCoeff
  rw [show (∑ I:DetIndex (d+d) 2,star (wickQuadCreEmbed w I)*v I)=
      ∑ P:(Σ h:Fin 3,DetIndex d h.val×DetIndex d (2-h.val)),star (wickQuadCreEmbed w ((normalIndexEquiv d 2).symm P))*v ((normalIndexEquiv d 2).symm P) from
      (Fintype.sum_equiv (normalIndexEquiv d 2).symm _ _ (fun P=>rfl)).symm]
  rw [Fintype.sum_sigma,Fin.sum_univ_three]
  have hzero (h:Fin 3) (hh:h.val≠2) :
      (∑ P:DetIndex d h.val×DetIndex d (2-h.val),star (wickQuadCreEmbed w ((normalIndexEquiv d 2).symm ⟨h,P⟩))*v ((normalIndexEquiv d 2).symm ⟨h,P⟩))=0:=by
    apply Finset.sum_eq_zero
    intro P _
    unfold wickQuadCreEmbed
    change star (onPairSet w (blockLeft (blockUnion P.1.val P.2.val)))*_=0
    rw [blockLeft_union,onPairSet,dif_neg (by rw [P.1.property]; exact hh),star_zero,zero_mul]
  rw [hzero 0 (by decide),hzero 1 (by decide),zero_add,zero_add]
  rw [Fintype.sum_prod_type]
  change (∑ I:DetIndex d 2, ∑ K:DetIndex d 0, _)=_
  simp only [Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro I _
  unfold wickQuadCreEmbed normalCoeff
  change star (onPairSet w (blockLeft (blockUnion I.val ∅)))*_ = _
  rw [blockLeft_union,onPairSet,dif_pos I.property]
  rfl

theorem wickQuadAnnEmbed_inner (w:Form d 2) (v:Form (d+d) 2) :
    inner (wickQuadAnnEmbed w) v=star (inner w (wickQuadAnnCoeff v)) := by
  classical
  unfold inner wickQuadAnnCoeff
  rw [star_sum]
  simp only [star_mul,star_star,star_neg]
  rw [show (∑ I:DetIndex (d+d) 2,star (wickQuadAnnEmbed w I)*v I)=
      ∑ P:(Σ h:Fin 3,DetIndex d h.val×DetIndex d (2-h.val)),star (wickQuadAnnEmbed w ((normalIndexEquiv d 2).symm P))*v ((normalIndexEquiv d 2).symm P) from
      (Fintype.sum_equiv (normalIndexEquiv d 2).symm _ _ (fun P=>rfl)).symm]
  rw [Fintype.sum_sigma,Fin.sum_univ_three]
  have hzero (h:Fin 3) (hh:h.val≠0) :
      (∑ P:DetIndex d h.val×DetIndex d (2-h.val),star (wickQuadAnnEmbed w ((normalIndexEquiv d 2).symm ⟨h,P⟩))*v ((normalIndexEquiv d 2).symm ⟨h,P⟩))=0:=by
    apply Finset.sum_eq_zero
    intro P _
    unfold wickQuadAnnEmbed
    change star (-star (onPairSet w (blockRight (blockUnion P.1.val P.2.val))))*_=0
    rw [blockRight_union,onPairSet,dif_neg (by rw [P.2.property]; omega),star_zero,neg_zero,star_zero,zero_mul]
  rw [hzero 1 (by decide),hzero 2 (by decide),add_zero,add_zero]
  rw [Fintype.sum_prod_type]
  change (∑ K:DetIndex d 0, ∑ I:DetIndex d 2, _)=_
  rw [Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro I _
  unfold wickQuadAnnEmbed normalCoeff
  change star (-star (onPairSet w (blockRight (blockUnion ∅ I.val))))*_ = _
  rw [blockRight_union,onPairSet,dif_pos I.property,star_neg,star_star]
  change -w I * v ((normalIndexEquiv d 2).symm ⟨0,(emptyDet d,I)⟩)=_
  ring

end
end YangEvenCuts
