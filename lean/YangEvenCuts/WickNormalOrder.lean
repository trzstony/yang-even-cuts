import YangEvenCuts.WickWords

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem wickWord_unmatched (b:ℝ) (L:List (WickLabel d))
    (h:L.Pairwise (fun a c=>wickD b a c=0)) :
    wickWord b L=(L.map (wickLetter d)).prod := by
  induction L with
  | nil => rw [wickWord_nil]; rfl
  | cons a L ih =>
    rw [wickWord_cons,ih (List.pairwise_cons.mp h).2]
    have hz:(∑ j:Fin L.length,((-1:ℂ)^j.val*wickD b a (L.get j)) • wickWord b (L.eraseIdx j.val))=0:=by
      apply Finset.sum_eq_zero
      intro j _
      rw [(List.pairwise_cons.mp h).1 (L.get j) (List.get_mem _ _),mul_zero,zero_smul]
    rw [hz,sub_zero]
    rfl

theorem wickWord_cre_ann_pairwise_zero (C A:List (Fin d)) :
    ((C.map (Fin.castAdd d))++(A.map (Fin.natAdd d))).Pairwise (fun a c=>wickD 0 a c=0) := by
  have hC:(C.map (Fin.castAdd d)).Pairwise (fun a c=>wickD 0 a c=0):=by
    apply List.pairwise_map.mpr
    induction C with
    | nil => simp
    | cons i L ih => exact List.pairwise_cons.mpr ⟨fun j _=>wickD_LL 0 i j,ih⟩
  have hA:(A.map (Fin.natAdd d)).Pairwise (fun a c=>wickD 0 a c=0):=by
    apply List.pairwise_map.mpr
    induction A with
    | nil => simp
    | cons i L ih => exact List.pairwise_cons.mpr ⟨fun j _=>wickD_RR 0 i j,ih⟩
  rw [List.pairwise_append]
  refine ⟨hC,hA,?_⟩
  intro a ha c hc
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hc
  rw [wickD_LR]
  split_ifs <;> norm_num

theorem wickWord_normal_zero (C A:List (Fin d)) :
    wickWord 0 ((C.map (Fin.castAdd d))++(A.map (Fin.natAdd d)))=
      (C.map (Reused.cre (ι:=Fin d))).prod*(A.map (Reused.ann (ι:=Fin d))).prod := by
  rw [wickWord_unmatched _ _ (wickWord_cre_ann_pairwise_zero C A)]
  rw [List.map_append,List.prod_append,List.map_map,List.map_map]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro i _
    exact wickLetter_left i
  · congr 1
    apply List.map_congr_left
    intro i _
    exact wickLetter_right i

end
end YangEvenCuts
