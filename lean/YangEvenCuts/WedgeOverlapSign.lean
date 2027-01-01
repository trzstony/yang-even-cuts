import YangEvenCuts.ExchangeMaskSign

namespace YangEvenCuts
open scoped BigOperators

/-- The alternating overlap cancels every nonempty doubly occupied set. -/
theorem doubleAlternating_sum {ι:Type*} [DecidableEq ι] (E:Finset ι) :
    (∑ D∈E.powerset,(-1:ℂ)^(E\D).card) = if E=∅ then 1 else 0 := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert i E hi ih =>
    rw [Finset.sum_powerset_insert hi]
    have hstay : ∀ D∈E.powerset,(-1:ℂ)^((insert i E)\D).card=-((-1:ℂ)^(E\D).card) := by
      intro D hD
      have hn:i∉D:=fun h=>hi ((Finset.mem_powerset.mp hD) h)
      have he:(insert i E)\D=insert i (E\D) := by ext j; by_cases hj:j=i <;> simp_all
      rw [he,Finset.card_insert_of_notMem (by simp [hi]),pow_succ]
      ring
    have hswitch : ∀ D∈E.powerset,(-1:ℂ)^((insert i E)\(insert i D)).card=(-1:ℂ)^(E\D).card := by
      intro D hD
      have he:(insert i E)\(insert i D)=E\D := by
        ext j
        by_cases hj:j=i <;> simp_all
      rw [he]
    rw [Finset.sum_congr rfl hstay,Finset.sum_congr rfl hswitch,Finset.sum_neg_distrib,neg_add_cancel]
    simp

theorem even_sub_count_sign (p i j:ℕ) (hp:Even p) (h:p=i+j) :
    (-1:ℂ)^i=(-1:ℂ)^j := by
  obtain ⟨k,hk⟩:=hp
  have he : (-1:ℂ)^(i+j)=1 := by
    rw [← h,hk,← two_mul,pow_mul]
    norm_num
  rw [pow_add] at he
  have hs : (-1:ℂ)^j*(-1:ℂ)^j=1 := by
    rw [← mul_pow]; norm_num
  calc
    _ = ((-1:ℂ)^i * (-1:ℂ)^j)*(-1:ℂ)^j := by rw [mul_assoc,hs,mul_one]
    _ = _ := by rw [he,one_mul]

/-- Exact wedge shuffle factor for disjoint input and output
occupancies, obtained by expanding the two wedge shuffles. -/
theorem wedge_overlap_sign {d:ℕ} (K L I J:Finset (Fin d))
    (h:removalLabelsOK (K,L,I,J)) (hKL:Disjoint K L) (hIJ:Disjoint I J)
    (he:I.card=J.card) (hq:Even (L.card+J.card)) :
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
      rw [h₄,h₃,he,← pow_add]
      have ha: (-1:ℂ)^(J.card*L.card+J.card*L.card)=1 := by
        rw [← two_mul,pow_mul]; norm_num
      rw [ha,one_mul,one_mul]
      have hb: (-1:ℂ)^(J.card*J.card)=(-1:ℂ)^J.card := by
        by_cases hJ:Even J.card
        · obtain ⟨k,hk⟩:=hJ
          rw [hk,← two_mul,pow_mul]
          norm_num
        · have ho:Odd J.card:=Nat.not_even_iff_odd.mp hJ
          rw [Odd.neg_one_pow (ho.mul ho),Odd.neg_one_pow ho]
      rw [hb,← even_sub_count_sign (L.card+J.card) L.card J.card hq rfl]

end YangEvenCuts
