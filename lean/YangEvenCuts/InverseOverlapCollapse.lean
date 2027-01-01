import YangEvenCuts.InverseOverlapReindex

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

noncomputable def inverseOverlapDisjointTerm {d:ℕ} (x y:Reused.Fk (Fin d)) (S T M:Finset (Fin d)) : ℂ :=
  (-1:ℂ)^((T\S)\M).card*shuffleSign (singleSet S T\M) M*
    x S*star (x (switchSet S T M))*star (y (switchSet T S M))*y T

theorem inverseOverlapReturnTerm_sum_double {d:ℕ} (x y:Reused.Fk (Fin d)) (S T M:Finset (Fin d)) :
    (∑ D:Finset (Fin d),if returnLabelsOK (S,T,M,D) then inverseOverlapReturnTerm x y (S,T,M,D) else 0)=
      if M⊆singleSet S T ∧ Disjoint S T then inverseOverlapDisjointTerm x y S T M else 0 := by
  by_cases hm:M⊆singleSet S T
  · have he:(∑ D:Finset (Fin d),if returnLabelsOK (S,T,M,D) then inverseOverlapReturnTerm x y (S,T,M,D) else 0)=
        ∑ D∈(S∩T).powerset,inverseOverlapReturnTerm x y (S,T,M,D) := by
      rw [show (S∩T).powerset=Finset.univ.filter (fun D:Finset (Fin d)=>D⊆S∩T) by ext D; simp,Finset.sum_filter]
      simp only [returnLabelsOK,hm,true_and]
    rw [he]
    calc
      _ = inverseOverlapDisjointTerm x y S T M * ∑ D∈(S∩T).powerset,(-1:ℂ)^((S∩T)\D).card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D hD
        unfold inverseOverlapReturnTerm inverseOverlapDisjointTerm
        simp only [Prod.fst,Prod.snd]
        ring
      _ = _ := by
        rw [doubleAlternating_sum]
        by_cases hd:Disjoint S T
        · simp [hm,hd,Finset.disjoint_iff_inter_eq_empty.mp hd]
        · have hn:S∩T≠∅:=fun h=>hd (Finset.disjoint_iff_inter_eq_empty.mpr h)
          simp [hm,hd,hn]
  · simp [returnLabelsOK,hm]

theorem inverse_overlap_inner_disjoint {d:ℕ} (t:Fin d→ℝ) (ht:∀ i,0<t i)
    (x y:Reused.Fk (Fin d)) :
    ⟪inverseOverlapLeft t x,inverseOverlapRight t y⟫_ℂ=
      ∑ S:Finset (Fin d),∑ T:Finset (Fin d),∑ M:Finset (Fin d),
        if M⊆singleSet S T ∧ Disjoint S T then inverseOverlapDisjointTerm x y S T M else 0 := by
  rw [inverse_overlap_inner_reindexed t ht x y]
  simp only [Fintype.sum_prod_type,inverseOverlapReturnTerm_sum_double]

end YangEvenCuts
