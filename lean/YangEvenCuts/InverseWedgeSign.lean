import YangEvenCuts.InverseOverlapCollapse
import YangEvenCuts.InverseGaugeParity
namespace YangEvenCuts
open scoped BigOperators
theorem inverse_wedge_overlap_sign {d:ℕ} (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) (hKL:Disjoint K L) (hIJ:Disjoint I J)
    (he:Even (I.card+J.card)) (hq:Even (L.card+J.card)) :
    shuffleSign (K∪I) (L∪J)*shuffleSign (K∪J) (L∪I)=
      (-1:ℂ)^L.card*(removalPairSign K I J*removalPairSign L I J) := by
  rw [shuffleSign_union_left _ _ _ h.1,shuffleSign_union_left _ _ _ h.2.1]
  rw [shuffleSign_union_right _ _ _ h.2.2.2,shuffleSign_union_right _ _ _ h.2.2.2,
    shuffleSign_union_right _ _ _ h.2.2.1,shuffleSign_union_right _ _ _ h.2.2.1]
  rw [removalPairSign_shuffle,removalPairSign_shuffle]
  have h₁:=shuffleSign_swap_mul I L h.2.2.1.symm
  have h₂:=shuffleSign_swap_mul J L h.2.2.2.symm
  have h₃:=shuffleSign_swap_mul I J hIJ
  have h₄:=shuffleSign_sq K L
  have hs₁:shuffleSign I L=(-1:ℂ)^(I.card*L.card)*shuffleSign L I :=
    shuffleSign_swap I L h.2.2.1.symm
  have hs₂:shuffleSign J L=(-1:ℂ)^(J.card*L.card)*shuffleSign L J :=
    shuffleSign_swap J L h.2.2.2.symm
  rw [hs₁,hs₂]
  calc
    _ = (shuffleSign K L*shuffleSign K L)*
        ((-1:ℂ)^(I.card*L.card)*(-1:ℂ)^(J.card*L.card))*
        (shuffleSign I J*shuffleSign J I)*
        (shuffleSign K I*shuffleSign K J*(shuffleSign L I*shuffleSign L J)) := by ring
    _ = _ := by
      rw [h₄,h₃,← pow_add,←Nat.add_mul,inverse_neg_pow_even _ (he.mul_right _) ,one_mul,one_mul]
      have hb:(-1:ℂ)^(I.card*J.card)=(-1:ℂ)^J.card:=by
        by_cases hJ:Even J.card
        · rw [inverse_neg_pow_even _ (hJ.mul_left _),inverse_neg_pow_even _ hJ]
        · have hi:Odd I.card:=by
            rw [Nat.even_iff] at he hJ
            rw [Nat.odd_iff]; omega
          have hj:=Nat.not_even_iff_odd.mp hJ
          rw [Odd.neg_one_pow (hi.mul hj),Odd.neg_one_pow hj]
      rw [hb,←even_sub_count_sign (L.card+J.card) L.card J.card hq rfl]
end YangEvenCuts
