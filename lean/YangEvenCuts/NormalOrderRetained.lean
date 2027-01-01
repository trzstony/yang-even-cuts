import YangEvenCuts.NormalOrderTermRecurrence
namespace YangEvenCuts
open scoped BigOperators
variable {d:ℕ}

theorem normal_sdiff_insert (a:Fin d) (I S:Finset (Fin d)) (ha:a∉S):
    (insert a I)\S=insert a (I\S):=by
  ext x
  by_cases h:x=a
  · subst x; simp [ha]
  · simp [h]

theorem normal_shuffle_insert (a:Fin d) (S A:Finset (Fin d)) (hS:∀ i∈S,a < i) (hA:a∉A):
    shuffleSign S (insert a A)=(-1:ℂ)^S.card*shuffleSign S A:=by
  rw [←Finset.singleton_union,shuffleSign_union_right _ _ _ (Finset.disjoint_singleton_left.mpr hA),
    shuffleSign_singleton_min_r a S hS]

theorem normalTerm_retain_left (a:Fin d) (I J S:Finset (Fin d)) (hi:∀ i∈I,a < i)
    (hs:S⊆I) (hsj:S⊆J):
    normalTerm (insert a I) J S=(-1:ℂ)^J.card • (normalTerm I J S*Reused.ann a):=by
  have hai:a∉I:=fun ha=>lt_irrefl a (hi a ha)
  have has:a∉S:=fun ha=>hai (hs ha)
  have haA:a∉I\S:=fun ha=>hai (Finset.mem_sdiff.mp ha).1
  unfold normalTerm normalTermSign
  rw [normal_sdiff_insert a I S has,Finset.card_insert_of_notMem haA,
    normal_shuffle_insert a S (I\S) (fun i h=>hi i (hs h)) haA,
    normalAnn_insert_min a (I\S) (fun i h=>hi i (Finset.mem_sdiff.mp h).1),
    ←mul_assoc,smul_mul_assoc,smul_smul]
  congr 1
  have hc:(J\S).card+S.card=J.card:=by rw [Finset.card_sdiff_of_subset hsj]; exact Nat.sub_add_cancel (Finset.card_le_card hsj)
  rw [Nat.add_mul,one_mul,pow_add,←hc,pow_add]
  ring

theorem normalTerm_retain_right (a:Fin d) (I J S:Finset (Fin d)) (hj:∀ j∈J,a < j)
    (hs:S⊆J) (hsi:S⊆I):
    normalTerm I (insert a J) S=(-1:ℂ)^I.card • (Reused.cre a*normalTerm I J S):=by
  have haj:a∉J:=fun ha=>lt_irrefl a (hj a ha)
  have has:a∉S:=fun ha=>haj (hs ha)
  have haB:a∉J\S:=fun ha=>haj (Finset.mem_sdiff.mp ha).1
  unfold normalTerm normalTermSign
  rw [normal_sdiff_insert a J S has,Finset.card_insert_of_notMem haB,
    normal_shuffle_insert a S (J\S) (fun i h=>hj i (hs h)) haB,
    normalCre_insert_min a (J\S) (fun i h=>hj i (Finset.mem_sdiff.mp h).1),
    mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  have hc:(I\S).card+S.card=I.card:=by rw [Finset.card_sdiff_of_subset hsi]; exact Nat.sub_add_cancel (Finset.card_le_card hsi)
  rw [Nat.mul_add,mul_one,pow_add,←hc,pow_add]
  ring

theorem normalTerm_retain_both (a:Fin d) (I J S:Finset (Fin d)) (hi:∀ i∈I,a < i)
    (hj:∀ j∈J,a < j) (hs:S⊆I) (hsj:S⊆J):
    normalTerm (insert a I) (insert a J) S=
      -((-1:ℂ)^(I.card+J.card) • (Reused.cre a*normalTerm I J S*Reused.ann a)):=by
  rw [normalTerm_retain_left a I (insert a J) S hi hs (hsj.trans (Finset.subset_insert a J)),
    normalTerm_retain_right a I J S hj hsj hs,Finset.card_insert_of_notMem (fun ha=>lt_irrefl a (hj a ha)),
    smul_mul_assoc,smul_smul,←pow_add,pow_add,←neg_smul]
  congr 1
  rw [pow_succ,pow_add]
  ring

end YangEvenCuts
