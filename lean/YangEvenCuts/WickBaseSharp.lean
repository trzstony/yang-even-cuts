import YangEvenCuts.WickQuadraticOperators
import YangEvenCuts.WickSharpWords
import YangEvenCuts.WickQuadraticSpace

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickSharp_pure_pair_delta (I:DetIndex d 2) :
    wickSharp (fockDelta (blockUnion I.val (∅:Finset (Fin d))))=
      -(fockDelta (blockUnion (∅:Finset (Fin d)) I.val)) := by
  obtain ⟨i,j,hij,he⟩:=Finset.card_eq_two.mp I.property
  have aux (a c:Fin d) (h:a<c) (he:I.val={a,c}) : wickSharp (fockDelta (blockUnion I.val (∅:Finset (Fin d))))=
      -(fockDelta (blockUnion (∅:Finset (Fin d)) I.val)) := by
    rw [wickSharp_delta,blockUnion_sort,Finset.sort_empty,List.map_nil,List.append_nil,he,pair_sort_lt a c h]
    simp only [List.map_cons,List.map_nil,wickSharpWord,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.map_append,
      wickPartner_left]
    rw [wickExteriorWord_swap_head]
    congr 1
    rw [←wickExteriorWord_sorted,blockUnion_sort,Finset.sort_empty,List.map_nil,List.nil_append,pair_sort_lt a c h]
    rfl
  rcases lt_or_gt_of_ne hij with h|h
  · exact aux i j h he
  · exact aux j i h (he.trans (Finset.pair_comm _ _))

theorem wickQuadCre_delta_sum (w:Form d 2) :
    gradeEmbed (wickQuadCreEmbed w)=∑ I:DetIndex d 2,w I • fockDelta (blockUnion I.val (∅:Finset (Fin d))) := by
  classical
  ext S
  rw [gradeEmbed_at,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [PiLp.smul_apply,fockDelta_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases h:(blockLeft S).card=2
  · let I:DetIndex d 2:=⟨blockLeft S,h⟩
    by_cases hc:S.card=2
    · have hr:blockRight S=∅:=by
        apply Finset.card_eq_zero.mp
        have hh:=blockUnion_card (blockLeft S) (blockRight S)
        rw [blockUnion_split,hc,h] at hh
        omega
      have he:blockUnion I.val (∅:Finset (Fin d))=S:=by rw [show I.val=blockLeft S from rfl,←hr,blockUnion_split]
      rw [dif_pos hc,Finset.sum_eq_single I]
      · rw [if_pos he.symm]
        simp [wickQuadCreEmbed,onPairSet,h,I]
      · intro J _ hJ
        rw [if_neg (fun hj=>hJ (Subtype.ext (by
          have hh:=congrArg blockLeft hj
          rw [blockLeft_union] at hh
          exact hh.symm)))]
      · simp
    · rw [dif_neg hc]
      symm
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (fun he=>hc (by rw [he,blockUnion_card,J.property]; simp))]
  · split_ifs with hc
    · simp only [wickQuadCreEmbed,onPairSet,dif_neg h]
      symm
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (fun he=>h (by rw [he,blockLeft_union,J.property]))]
    · symm
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (fun he=>hc (by rw [he,blockUnion_card,J.property]; simp))]

theorem wickQuadAnn_delta_sum (w:Form d 2) :
    gradeEmbed (wickQuadAnnEmbed w)=∑ I:DetIndex d 2,(-star (w I)) • fockDelta (blockUnion (∅:Finset (Fin d)) I.val) := by
  classical
  ext S
  rw [gradeEmbed_at,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [PiLp.smul_apply,fockDelta_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases h:(blockRight S).card=2
  · let I:DetIndex d 2:=⟨blockRight S,h⟩
    by_cases hc:S.card=2
    · have hl:blockLeft S=∅:=by
        apply Finset.card_eq_zero.mp
        have hh:=blockUnion_card (blockLeft S) (blockRight S)
        rw [blockUnion_split,hc,h] at hh
        omega
      have he:blockUnion (∅:Finset (Fin d)) I.val=S:=by rw [show I.val=blockRight S from rfl,←hl,blockUnion_split]
      rw [dif_pos hc,Finset.sum_eq_single I]
      · rw [if_pos he.symm]
        simp [wickQuadAnnEmbed,onPairSet,h,I]
      · intro J _ hJ
        rw [if_neg (fun hj=>hJ (Subtype.ext (by
          have hh:=congrArg blockRight hj
          rw [blockRight_union] at hh
          exact hh.symm)))]
      · simp
    · rw [dif_neg hc]
      symm
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (fun he=>hc (by rw [he,blockUnion_card,J.property]; simp))]
  · split_ifs with hc
    · simp only [wickQuadAnnEmbed,onPairSet,dif_neg h,star_zero,neg_zero]
      symm
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (fun he=>h (by rw [he,blockRight_union,J.property]))]
    · symm
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (fun he=>hc (by rw [he,blockUnion_card,J.property]; simp))]

theorem wickQuadEmbed_sharp (w:Form d 2) :
    wickSharp (gradeEmbed (wickQuadCreEmbed w))=gradeEmbed (wickQuadAnnEmbed w) := by
  rw [wickQuadCre_delta_sum,wickQuadAnn_delta_sum,wickSharp_sum]
  simp only [wickSharp_smul,wickSharp_pure_pair_delta,smul_neg,neg_smul]


end
end YangEvenCuts
