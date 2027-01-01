import YangEvenCuts.WickMultiContract

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickExterior_ann_missing (a:WickLabel d) (L:List (WickLabel d)) (h:a∉L) :
    Reused.ann a (wickExteriorWord L)=0 := by
  induction L with
  | nil => exact wickExteriorWord_ann_vacuum a
  | cons c L ih =>
    have hac:a≠c:=fun e=>h (e ▸ List.mem_cons_self)
    have hl:a∉L:=fun hh=>h (List.mem_cons_of_mem _ hh)
    rw [wickExteriorWord_cons,aux_ann_cre_apply,if_neg hac,ih hl,map_zero,sub_zero]

theorem wickOrderedAnn_move_cre (a:WickLabel d) (A:List (WickLabel d)) (v:Reused.Fk (WickLabel d))
    (h:a∉A) :
    wickOrderedAnn A (Reused.cre a v)=(-1:ℂ)^A.length • Reused.cre a (wickOrderedAnn A v) := by
  induction A generalizing v with
  | nil => simp [wickOrderedAnn]
  | cons c A ih =>
    have hac:c≠a:=fun e=>h (e ▸ List.mem_cons_self)
    have ha:a∉A:=fun hh=>h (List.mem_cons_of_mem _ hh)
    rw [wickOrderedAnn_cons_apply,wickOrderedAnn_cons_apply,aux_ann_cre_apply,if_neg hac,zero_sub,map_neg,ih _ ha]
    simp only [List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]

theorem wickLeftContract_word (I:Finset (WickLabel d)) (L:List (WickLabel d)) (hn:L.Nodup) :
    wickOrderedAnn (L.filter (·∈I)) (wickExteriorWord L)=
      (-1:ℂ)^wickLeftPhase I L • wickExteriorWord (L.filter (·∉I)) := by
  induction L with
  | nil => simp [wickOrderedAnn,wickLeftPhase]
  | cons a L ih =>
    have ha:a∉L:=(List.nodup_cons.mp hn).1
    have hL:= (List.nodup_cons.mp hn).2
    by_cases hi:a∈I
    · simp only [List.filter_cons,hi,decide_true,if_true,not_true_eq_false,decide_false,if_false,
        wickExteriorWord_cons,wickOrderedAnn_cons_apply,aux_ann_cre_apply,if_pos rfl,wickLeftPhase]
      rw [wickExterior_ann_missing _ _ ha,map_zero,sub_zero,ih hL]
      simp
    · have hf:a∉L.filter (·∈I):=fun h=>ha (List.mem_filter.mp h).1
      simp [List.filter_cons,hi,wickExteriorWord_cons,wickLeftPhase,wickOrderedAnn_move_cre _ _ _ hf,ih hL,smul_smul,pow_add,map_smul]

end
end YangEvenCuts
