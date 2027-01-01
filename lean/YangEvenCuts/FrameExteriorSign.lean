import YangEvenCuts.FrameExteriorOrthonormal

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
theorem frameWord_sorted_insert (e:Frame (2*n)) (i:Fin (2*n)) (S:Finset (Fin (2*n))) :
    star (frameAnn e i) (frameWord e S.sort)=
      if i∈S then 0 else Reused.sg i S • frameWord e (insert i S).sort := by
  classical
  by_cases hi:i∈S
  · rw [if_pos hi]
    have hL:i∈S.sort:=(Finset.mem_sort (fun a b:Fin (2*n)=>a≤b)).mpr hi
    have hh := @frameWord_cre_present n e i (S.sort (fun a b=>a≤b)) hL
    exact hh
  rw [if_neg hi]
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases he:S=∅
    · subst S
      simp [frameWord,Reused.sg]
    · let j:=S.min' (Finset.nonempty_iff_ne_empty.mpr he)
      let R:=S.erase j
      have hj:j∈S:=Finset.min'_mem _ _
      have hjR:j∉R:=Finset.notMem_erase _ _
      have hR:R⊂S:=Finset.erase_ssubset hj
      have hSR:insert j R=S:=Finset.insert_erase hj
      have hiR:i∉R:=fun h=>hi (Finset.mem_of_mem_erase h)
      have hij:i≠j:=fun h=>hi (h.symm ▸ hj)
      have hsort:S.sort=j::R.sort:=by
        conv_lhs => rw [←hSR]
        apply Finset.sort_insert
        · intro x hx
          exact Finset.min'_le S x (Finset.mem_of_mem_erase hx)
        · exact hjR
      have ihR:=ih R hR hiR
      by_cases hij' : i < j
      · have hsort':(insert i S).sort=i::S.sort:=by
          apply Finset.sort_insert
          · intro x hx
            exact hij'.le.trans (Finset.min'_le S x hx)
          · exact hi
        have hs:Reused.sg i S=1:=by
          unfold Reused.sg
          have hf : S.filter (fun x => x < i) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            exact (not_lt_of_ge (hij'.le.trans (Finset.min'_le S x (Finset.mem_filter.mp hx).1))) (Finset.mem_filter.mp hx).2
          simp [hf]
        rw [hsort',frameWord,hs,one_smul]
      · have hji : j < i :=lt_of_le_of_ne (le_of_not_gt hij') (Ne.symm hij)
        have hsort':(insert i S).sort=j::(insert i R).sort:=by
          rw [←hSR,Finset.insert_comm]
          apply Finset.sort_insert
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl|hx
            · exact hji.le
            · exact Finset.min'_le S x (Finset.mem_of_mem_erase hx)
          · simp [hij.symm,hjR]
        have hsg:Reused.sg i S= -Reused.sg i R:=by
          rw [←hSR,Reused.sg_insert hjR,if_pos hji,neg_one_mul]
        rw [hsort,frameWord,←mul_apply_eq_comp,frameCre_anti e i j,LinearMap.neg_apply,mul_apply_eq_comp,ihR,
          map_smul,hsort',frameWord,hsg,neg_smul]

end
end YangEvenCuts
