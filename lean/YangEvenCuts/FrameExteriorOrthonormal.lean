import YangEvenCuts.FrameExteriorBasis

namespace YangEvenCuts
open scoped InnerProductSpace BigOperators
section
variable {n:ℕ}

theorem frameWord_sorted_inner (e:Frame (2*n)) (S T:Finset (Fin (2*n))) :
    Inner.inner ℂ (frameWord e S.sort) (frameWord e T.sort)=if S=T then 1 else 0 := by
  classical
  by_cases h:S=T
  · subst T
    rw [if_pos rfl,inner_self_eq_norm_sq_to_K,frameWord_norm e _ (Finset.sort_nodup _ _)]
    norm_num
  · rw [if_neg h]
    by_cases hst:S⊆T
    · obtain ⟨i,hi,hn⟩:=Finset.not_subset.mp (show ¬ T⊆S from fun ht=>h (Finset.Subset.antisymm hst ht))
      have hit:i∈T.sort:=(Finset.mem_sort (fun a b:Fin (2*n)=>a≤b)).mpr hi
      have his:i∉S.sort:=fun hh=>hn ((Finset.mem_sort (fun a b:Fin (2*n)=>a≤b)).mp hh)
      have hz:= @frameWord_inner_zero_of_mem_notMem n e i (T.sort (fun a b=>a≤b)) (S.sort (fun a b=>a≤b)) hit his
      rw [←inner_conj_symm, hz,map_zero]
    · obtain ⟨i,hi,hn⟩:=Finset.not_subset.mp hst
      have his:i∈S.sort:=(Finset.mem_sort (fun a b:Fin (2*n)=>a≤b)).mpr hi
      have hit:i∉T.sort:=fun hh=>hn ((Finset.mem_sort (fun a b:Fin (2*n)=>a≤b)).mp hh)
      exact @frameWord_inner_zero_of_mem_notMem n e i (S.sort (fun a b=>a≤b)) (T.sort (fun a b=>a≤b)) his hit

end
end YangEvenCuts
