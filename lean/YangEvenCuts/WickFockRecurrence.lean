import YangEvenCuts.WickSortedWords

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickWord_cons_sort (b:ℝ) (a:WickLabel d) (S:Finset (WickLabel d)) :
    wickWord b (a::S.sort)=wickFock b (Reused.cre a (fockDelta S)) := by
  classical
  rw [fockDelta_cre]
  by_cases ha:a∈S
  · rw [if_pos ha,map_zero]
    apply wickWord_nonNodup_zero
    simp [ha]
  · rw [if_neg ha,map_smul,wickFock_delta]
    have hs:=sort_insert_split a S ha
    have ht:=sort_split_missing a S ha
    have hm:=wickWord_move b a [] (S.filter (·<a)).sort (S.filter (a<·)).sort
    simp only [List.nil_append,Finset.length_sort] at hm
    rw [hs,Reused.sg,hm,smul_smul,← mul_pow]
    norm_num
    rw [ht]

theorem wickListContract_sort (b:ℝ) (a:WickLabel d) (S:Finset (WickLabel d)) :
    wickListContract b a (wickWord b) S.sort=
      wickD b a (wickPartner d a) • wickFock b (Reused.ann (wickPartner d a) (fockDelta S)) := by
  classical
  rw [fockDelta_ann]
  let c:=wickPartner d a
  by_cases ha:c∈S
  · rw [if_pos ha,map_smul,wickFock_delta,smul_smul]
    have hn:c∉S.erase c:=Finset.notMem_erase _ _
    have hs:=sort_insert_split c (S.erase c) hn
    rw [Finset.insert_erase ha] at hs
    rw [hs,wickListContract_unique b a (wickWord b) _ _]
    · rw [Finset.length_sort,←sort_split_missing c (S.erase c) hn,Reused.sg,mul_comm]
    · change c∉((S.erase c).filter (·<c)).sort
      simp
    · change c∉((S.erase c).filter (c<·)).sort
      simp
  · rw [if_neg ha,map_zero,smul_zero]
    exact wickListContract_missing b a _ _ (by simpa using ha)

theorem wickFock_letter_left (b:ℝ) (a:WickLabel d) (v:Reused.Fk (WickLabel d)) :
    wickLetter d a * wickFock b v=
      wickFock b (Reused.cre a v)+wickD b a (wickPartner d a) • wickFock b (Reused.ann (wickPartner d a) v) := by
  classical
  have hd (S:Finset (WickLabel d)) :
      wickLetter d a*wickFock b (fockDelta S)=
        wickFock b (Reused.cre a (fockDelta S))+
        wickD b a (wickPartner d a) • wickFock b (Reused.ann (wickPartner d a) (fockDelta S)) := by
    rw [wickFock_delta,←wickWord_cons_sort b a S,←wickListContract_sort b a S,wickWord_cons_contract]
    abel
  rw [←fockDelta_span v]
  simp only [map_sum,map_smul,Finset.mul_sum,mul_smul_comm,Finset.smul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [hd,smul_add,smul_comm (wickD b a (wickPartner d a)) (v S)]

end
end YangEvenCuts
