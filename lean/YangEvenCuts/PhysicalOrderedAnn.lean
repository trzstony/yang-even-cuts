import YangEvenCuts.WickAnnPermutation

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

/-- Actual exterior monomial in the auxiliary label space. -/
noncomputable def physicalExteriorWord : List (Fin d)→Reused.Fk (Fin d)
  | []=>fockDelta ∅
  | a::L=>Reused.cre a (physicalExteriorWord L)

theorem physicalExteriorWord_nil : physicalExteriorWord ([]:List (Fin d))=fockDelta ∅:=rfl

theorem physicalExteriorWord_cons (a:Fin d) (L:List (Fin d)) :
    physicalExteriorWord (a::L)=Reused.cre a (physicalExteriorWord L):=rfl

theorem physicalExteriorWord_sorted (S:Finset (Fin d)) :
    physicalExteriorWord S.sort=fockDelta S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases he:S=∅
    · subst S; simpa using physicalExteriorWord_nil (d:=d)
    · let a:=S.min' (Finset.nonempty_iff_ne_empty.mpr he)
      have ha:a∈S:=Finset.min'_mem _ _
      have hn:a∉S.erase a:=Finset.notMem_erase _ _
      have hs:(S.erase a).card<S.card:=Finset.card_erase_lt_of_mem ha
      have hsort:S.sort=a::(S.erase a).sort:=by
        conv_lhs => rw [←Finset.insert_erase ha]
        apply Finset.sort_insert
        · intro x hx
          exact Finset.min'_le S x (Finset.mem_of_mem_erase hx)
        · exact hn
      rw [hsort,physicalExteriorWord_cons,ih (S.erase a) (Finset.erase_ssubset ha),fockDelta_cre,if_neg hn,Finset.insert_erase ha]
      have hfilter:(S.erase a).filter (·<a)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (not_lt_of_ge (Finset.min'_le S x (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1))) (Finset.mem_filter.mp hx).2
      simp [Reused.sg,hfilter]

noncomputable def physicalOrderedAnn (A:List (Fin d)) : EndOp (Reused.Fk (Fin d)) :=
  match A with
  | []=>1
  | a::L=>physicalOrderedAnn L*Reused.ann a

theorem physicalOrderedAnn_star (A:List (Fin d)) (v:Reused.Fk (Fin d)) :
    star (physicalOrderedAnn A) v=wedgeFock (physicalExteriorWord A) v := by
  induction A with
  | nil => simp [physicalOrderedAnn,physicalExteriorWord_nil,wedgeFock_vacuum_left]
  | cons a A ih =>
    rw [physicalOrderedAnn,star_mul,Reused.star_ann,mul_apply_eq_comp,ih,physicalExteriorWord_cons,
      cre_eq_wedgeFock,cre_eq_wedgeFock,wedgeFock_assoc]

theorem physicalOrderedAnn_delta_coeff (I J:Finset (Fin d)) (v:Reused.Fk (Fin d)) :
    physicalOrderedAnn I.sort v J=if Disjoint I J then shuffleSign I J * v (I∪J) else 0 := by
  classical
  rw [←fockDelta_inner_left J,←LinearMap.adjoint_inner_left,←LinearMap.star_eq_adjoint,
    physicalOrderedAnn_star,physicalExteriorWord_sorted,wedgeFock_delta_delta]
  by_cases hd:Disjoint I J
  · rw [if_pos hd,if_pos hd,inner_smul_left,fockDelta_inner_left]
    simp [shuffleSign]
  · simp [hd]

theorem physicalOrderedAnn_partialContract {h a:ℕ} (I:DetIndex d h) (v:Form d (h+a)) :
    physicalOrderedAnn I.val.sort (gradeEmbed v)=gradeEmbed (partialContract v I) := by
  classical
  ext J
  rw [physicalOrderedAnn_delta_coeff]
  change _ = gradeEmbed (partialContract v I) J
  rw [gradeEmbed_at (partialContract v I) J]
  by_cases hj:J.card=a
  · rw [dif_pos hj]
    unfold partialContract cutCoeff
    by_cases hd:Disjoint I.val J
    · rw [dif_pos (show Disjoint I.val (⟨J,hj⟩:DetIndex d a).val from hd),if_pos hd]
      rw [gradeEmbed_at,dif_pos (by rw [Finset.card_union_of_disjoint hd,I.property,hj])]
      rfl
    · simp [hd]
  · rw [dif_neg hj]
    by_cases hd:Disjoint I.val J
    · rw [if_pos hd,gradeEmbed_support _ _ (by rw [Finset.card_union_of_disjoint hd,I.property]; omega),mul_zero]
    · rw [if_neg hd]
theorem physicalOrderedAnn_append (L R:List (Fin d)) :
    physicalOrderedAnn (L++R)=physicalOrderedAnn R*physicalOrderedAnn L := by
  induction L with
  | nil => simp [physicalOrderedAnn]
  | cons a L ih => rw [List.cons_append,physicalOrderedAnn,ih,physicalOrderedAnn,mul_assoc]

theorem physicalAnn_anti (a c:Fin d) :
    Reused.ann a*Reused.ann c= -(Reused.ann c*Reused.ann a) :=
  eq_neg_of_add_eq_zero_left ((Reused.car_ann (ι:=Fin d)).anti a c)

theorem physicalOrderedAnn_perm_sign (L R:List (Fin d)) (h:L.Perm R) :
    ∃ σ:ℂ, (σ=1∨σ= -1) ∧ physicalOrderedAnn L=σ • physicalOrderedAnn R := by
  induction h with
  | nil => exact ⟨1,Or.inl rfl,by simp⟩
  | cons a h ih =>
    obtain ⟨σ,hσ,hh⟩:=ih
    refine ⟨σ,hσ,?_⟩
    rw [physicalOrderedAnn,physicalOrderedAnn,hh,smul_mul_assoc]
  | swap a c L =>
    refine ⟨-1,Or.inr rfl,?_⟩
    simp only [physicalOrderedAnn,neg_one_smul,mul_assoc]
    rw [physicalAnn_anti a c,mul_neg]
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨σ,hs,he⟩:=ih₁
    obtain ⟨τ,ht,hf⟩:=ih₂
    refine ⟨σ*τ,?_,by rw [he,hf,smul_smul]⟩
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num

theorem physicalOrderedAnn_perm_norm (L R:List (Fin d)) (h:L.Perm R) (v:Reused.Fk (Fin d)) :
    ‖physicalOrderedAnn L v‖=‖physicalOrderedAnn R v‖ := by
  obtain ⟨σ,hσ,he⟩:=physicalOrderedAnn_perm_sign L R h
  rw [he,LinearMap.smul_apply,norm_smul]
  rcases hσ with rfl|rfl <;> simp


end
end YangEvenCuts
