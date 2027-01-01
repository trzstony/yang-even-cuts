import YangEvenCuts.NormalOrderRetained
namespace YangEvenCuts
open scoped BigOperators
variable {d:ℕ}

noncomputable def normalSum (I J:Finset (Fin d)):EndOp (Reused.Fk (Fin d)):=
  ∑ S∈(I∩J).powerset,normalTerm I J S

theorem normalSum_min_left (a:Fin d) (I J:Finset (Fin d)) (hi:∀ i∈I,a < i) (hj:a∉J):
    normalSum (insert a I) J=(-1:ℂ)^J.card • (normalSum I J*Reused.ann a):=by
  have hE:(insert a I)∩J=I∩J:=by
    ext x
    by_cases hx:x=a
    · subst x; simp [hj]
    · simp [hx]
  unfold normalSum
  rw [hE,Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hsub:=Finset.mem_powerset.mp hS
  exact normalTerm_retain_left a I J S hi (hsub.trans Finset.inter_subset_left) (hsub.trans Finset.inter_subset_right)

theorem normalSum_min_right (a:Fin d) (I J:Finset (Fin d)) (hi:a∉I) (hj:∀ j∈J,a < j):
    normalSum I (insert a J)=(-1:ℂ)^I.card • (Reused.cre a*normalSum I J):=by
  have hE:I∩(insert a J)=I∩J:=by
    ext x
    by_cases hx:x=a
    · subst x; simp [hi]
    · simp [hx]
  unfold normalSum
  rw [hE,Finset.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hsub:=Finset.mem_powerset.mp hS
  exact normalTerm_retain_right a I J S hj (hsub.trans Finset.inter_subset_right) (hsub.trans Finset.inter_subset_left)

theorem normalSum_min_both (a:Fin d) (I J:Finset (Fin d)) (hi:∀ i∈I,a < i) (hj:∀ j∈J,a < j):
    normalSum (insert a I) (insert a J)=normalSum I J-
      (-1:ℂ)^(I.card+J.card) • (Reused.cre a*normalSum I J*Reused.ann a):=by
  have ha:a∉I∩J:=fun h=>lt_irrefl a (hi a (Finset.mem_inter.mp h).1)
  have hE:(insert a I)∩(insert a J)=insert a (I∩J):=by
    ext x
    by_cases hx:x=a <;> simp [hx]
  unfold normalSum
  rw [hE,Finset.sum_powerset_insert ha]
  have hkeep:(∑ S∈(I∩J).powerset,normalTerm (insert a I) (insert a J) S)=
      -( (-1:ℂ)^(I.card+J.card) • (Reused.cre a*(∑ S∈(I∩J).powerset,normalTerm I J S)*Reused.ann a)):=by
    rw [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hs:=Finset.mem_powerset.mp hS
    exact normalTerm_retain_both a I J S hi hj (hs.trans Finset.inter_subset_left) (hs.trans Finset.inter_subset_right)
  have hcontract:(∑ S∈(I∩J).powerset,normalTerm (insert a I) (insert a J) (insert a S))=
      ∑ S∈(I∩J).powerset,normalTerm I J S:=by
    apply Finset.sum_congr rfl
    intro S hS
    exact normalTerm_contract_min a I J S hi hj ((Finset.mem_powerset.mp hS).trans Finset.inter_subset_left)
  rw [hkeep,hcontract,sub_eq_add_neg,add_comm]

theorem normalSum_empty : normalSum (∅:Finset (Fin d)) ∅=1:=by
  simp [normalSum,normalTerm,normalTermSign,normalCre_empty,normalAnn_empty,shuffleSign]

/-- Full normal-order expansion in the genuine Fock representation,
with each contracted subset's exact sign, for arbitrary block sizes. -/
theorem normal_order_full (I J:Finset (Fin d)):
    normalAnn I*normalCre J=normalSum I J:=by
  classical
  let P:=I.card+J.card
  have h:∀ n:ℕ,∀ I J:Finset (Fin d),I.card+J.card=n→normalAnn I*normalCre J=normalSum I J:=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I J hn
      by_cases hU:(I∪J).Nonempty
      · let a:Fin d:=(I∪J).min' hU
        have ha:a∈I∪J:=Finset.min'_mem _ _
        have hmin:∀ j∈I∪J,a≤j:=fun j hj=>Finset.min'_le _ _ hj
        have hmI:∀ j∈I.erase a,a < j:=by
          intro j hj
          exact lt_of_le_of_ne (hmin j (Finset.mem_union_left J (Finset.mem_of_mem_erase hj))) (Ne.symm (Finset.ne_of_mem_erase hj))
        have hmJ:∀ j∈J.erase a,a < j:=by
          intro j hj
          exact lt_of_le_of_ne (hmin j (Finset.mem_union_right I (Finset.mem_of_mem_erase hj))) (Ne.symm (Finset.ne_of_mem_erase hj))
        by_cases hai:a∈I
        · by_cases haj:a∈J
          · have hsmall:(I.erase a).card+(J.erase a).card<n:=by
              have h1:=Finset.card_erase_lt_of_mem hai
              have h2:=Finset.card_erase_lt_of_mem haj
              omega
            have H:=ih _ hsmall (I.erase a) (J.erase a) rfl
            have hh:=normalAnn_min_common a (I.erase a) (J.erase a) hmI hmJ
            have hh' :=normalSum_min_both a (I.erase a) (J.erase a) hmI hmJ
            rw [Finset.insert_erase hai,Finset.insert_erase haj,H] at hh
            rw [Finset.insert_erase hai,Finset.insert_erase haj] at hh'
            exact hh.trans hh'.symm
          · have hsmall:(I.erase a).card+J.card<n:=by
              have h1:=Finset.card_erase_lt_of_mem hai
              omega
            have H:=ih _ hsmall (I.erase a) J rfl
            have hh:=normalAnn_min_left a (I.erase a) J hmI haj
            have hh':=normalSum_min_left a (I.erase a) J hmI haj
            rw [Finset.insert_erase hai,H] at hh
            rw [Finset.insert_erase hai] at hh'
            exact hh.trans hh'.symm
        · have haj:a∈J:=(Finset.mem_union.mp ha).resolve_left hai
          have hsmall:I.card+(J.erase a).card<n:=by
            have h1:=Finset.card_erase_lt_of_mem haj
            omega
          have H:=ih _ hsmall I (J.erase a) rfl
          have hh:=normalAnn_min_right a I (J.erase a) hai hmJ
          have hh':=normalSum_min_right a I (J.erase a) hai hmJ
          rw [Finset.insert_erase haj,H] at hh
          rw [Finset.insert_erase haj] at hh'
          exact hh.trans hh'.symm
      · have he:I∪J=∅:=Finset.not_nonempty_iff_eq_empty.mp hU
        have heI:I=∅:=(Finset.union_eq_empty.mp he).1
        have heJ:J=∅:=(Finset.union_eq_empty.mp he).2
        subst I J
        rw [normalAnn_empty,normalCre_empty,one_mul,normalSum_empty]
  exact h P I J rfl

theorem normal_order_equal_degree (I J:Finset (Fin d)) (h:I.card=J.card):
    normalAnn I*normalCre J=∑ S∈(I∩J).powerset,
      ((-1:ℂ)^(I.card-S.card)*shuffleSign S (I\S)*shuffleSign S (J\S)) •
        (normalCre (J\S)*normalAnn (I\S)):=by
  rw [normal_order_full,normalSum]
  apply Finset.sum_congr rfl
  intro S hS
  have hs:=Finset.mem_powerset.mp hS
  rw [normalTerm,normalTermSign_equal_degree I J S h (hs.trans Finset.inter_subset_left) (hs.trans Finset.inter_subset_right)]

end YangEvenCuts
