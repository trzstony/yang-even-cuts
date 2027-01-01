import YangEvenCuts.WickFockRecurrence

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

/-- Actual exterior monomial in the auxiliary label space. -/
noncomputable def wickExteriorWord : List (WickLabel d)→Reused.Fk (WickLabel d)
  | []=>fockDelta ∅
  | a::L=>Reused.cre a (wickExteriorWord L)

theorem wickExteriorWord_nil : wickExteriorWord ([]:List (WickLabel d))=fockDelta ∅:=rfl

theorem wickExteriorWord_cons (a:WickLabel d) (L:List (WickLabel d)) :
    wickExteriorWord (a::L)=Reused.cre a (wickExteriorWord L):=rfl

theorem wickExteriorWord_sorted (S:Finset (WickLabel d)) :
    wickExteriorWord S.sort=fockDelta S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases he:S=∅
    · subst S; simpa using wickExteriorWord_nil (d:=d)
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
      rw [hsort,wickExteriorWord_cons,ih (S.erase a) (Finset.erase_ssubset ha),fockDelta_cre,if_neg hn,Finset.insert_erase ha]
      have hfilter:(S.erase a).filter (·<a)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (not_lt_of_ge (Finset.min'_le S x (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1))) (Finset.mem_filter.mp hx).2
      simp [Reused.sg,hfilter]

theorem aux_ann_cre (a c:WickLabel d) :
    Reused.ann a*Reused.cre c+Reused.cre c*Reused.ann a=(if a=c then 1 else 0 : EndOp (Reused.Fk (WickLabel d))) := by
  simpa only [Reused.star_ann] using (Reused.car_ann (ι:=WickLabel d)).car a c

theorem aux_ann_cre_apply (a c:WickLabel d) (v:Reused.Fk (WickLabel d)) :
    Reused.ann a (Reused.cre c v)=(if a=c then v else 0)-Reused.cre c (Reused.ann a v) := by
  have h:=congrArg (fun T:EndOp (Reused.Fk (WickLabel d))=>T v) (aux_ann_cre a c)
  rw [LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp] at h
  have hh:(if a=c then 1 else 0 : EndOp (Reused.Fk (WickLabel d))) v=(if a=c then v else 0):=by split_ifs <;> simp
  rw [hh] at h
  exact eq_sub_of_add_eq h

theorem wickExteriorWord_ann_vacuum (a:WickLabel d) :
    Reused.ann a (wickExteriorWord [])=0 := by
  rw [wickExteriorWord_nil,fockDelta_ann]; simp

noncomputable def auxDelete (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) : Reused.Fk (WickLabel d) :=
  match L with
  | []=>0
  | c::L=>wickD b a c • wickExteriorWord L-Reused.cre c (auxDelete b a L)

theorem auxDelete_ann (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    auxDelete b a L=wickD b a (wickPartner d a) • Reused.ann (wickPartner d a) (wickExteriorWord L) := by
  induction L with
  | nil => rw [auxDelete,wickExteriorWord_ann_vacuum,smul_zero]
  | cons c L ih =>
    rw [auxDelete,ih,wickExteriorWord_cons,aux_ann_cre_apply,map_smul,smul_sub]
    by_cases hc:c=wickPartner d a
    · subst c; simp
    · rw [wickD_partner_support _ _ _ hc,zero_smul,if_neg (Ne.symm hc),smul_zero]

theorem auxDelete_sum (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    auxDelete b a L=∑ j:Fin L.length,((-1:ℂ)^j.val*wickD b a (L.get j)) • wickExteriorWord (L.eraseIdx j.val) := by
  induction L with
  | nil => simp [auxDelete]
  | cons c L ih =>
    rw [auxDelete,ih,map_sum]
    change _ = ∑ j:Fin (L.length+1),((-1:ℂ)^j.val*wickD b a ((c::L).get j)) • wickExteriorWord ((c::L).eraseIdx j.val)
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons,Fin.val_zero,pow_zero,one_mul,List.get_cons_zero,List.eraseIdx_cons_zero,
      Fin.val_succ,pow_succ,List.get_cons_succ,List.eraseIdx_cons_succ,mul_neg,mul_one,neg_mul,neg_smul,
      Finset.sum_neg_distrib,wickExteriorWord_cons,map_smul,sub_eq_add_neg]
    rfl

theorem wickExteriorWord_map_delete (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    wickFock b (auxDelete b a L)=wickListContract b a (fun R=>wickFock b (wickExteriorWord R)) L := by
  rw [auxDelete_sum,map_sum,wickListContract]
  simp only [map_smul]

theorem wickExteriorWord_map (b:ℝ) (L:List (WickLabel d)) :
    wickFock b (wickExteriorWord L)=wickWord b L := by
  have hh : ∀ n:ℕ, ∀ L:List (WickLabel d), L.length=n →
      wickFock b (wickExteriorWord L)=wickWord b L := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hn
      cases L with
      | nil => rw [wickExteriorWord_nil,wickFock_delta,Finset.sort_empty,wickWord_nil]
      | cons a L =>
        rw [wickExteriorWord_cons,wickWord_cons_contract]
        apply eq_sub_of_add_eq
        rw [←ih L.length (by simp at hn; omega) L rfl,wickFock_letter_left]
        have hd:wickListContract b a (wickWord b) L=wickFock b (auxDelete b a L):=by
          rw [wickExteriorWord_map_delete]
          apply wickListContract_congr
          intro j
          symm
          apply ih _ _ _ rfl
          have h:=List.length_eraseIdx_le L j.val
          simp at hn
          omega
        rw [hd,auxDelete_ann,map_smul]
  exact hh L.length L rfl

end
end YangEvenCuts
