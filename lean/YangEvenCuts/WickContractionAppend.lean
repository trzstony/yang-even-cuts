import YangEvenCuts.WickListContraction

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickListContract_append (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d)
    (L R:List (WickLabel d)) :
    wickListContract b a F (L++R)=
      wickListContract b a (fun L'=>F (L'++R)) L+
      (-1:ℂ)^L.length • wickListContract b a (fun R'=>F (L++R')) R := by
  induction L generalizing F with
  | nil => simp [wickListContract_nil]
  | cons c L ih =>
    rw [List.cons_append,wickListContract_cons,wickListContract_cons,ih (fun X=>F (c::X)),
      List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]
    simp only [List.cons_append]
    abel

theorem wickListContract_single (b:ℝ) (a c:WickLabel d) (F:List (WickLabel d)→WickOp d) :
    wickListContract b a F [c]=wickD b a c • F [] := by
  rw [wickListContract_cons,wickListContract_nil,sub_zero]

theorem wickListContract_snoc (b:ℝ) (a c:WickLabel d) (F:List (WickLabel d)→WickOp d)
    (L:List (WickLabel d)) :
    wickListContract b a F (L++[c])=wickListContract b a (fun R=>F (R++[c])) L+
      ((-1:ℂ)^L.length*wickD b a c) • F L := by
  rw [wickListContract_append,wickListContract_single,List.append_nil,smul_smul]

theorem wickD_real (b:ℝ) (a c:WickLabel d) : star (wickD b a c)=wickD b a c := by
  refine Fin.addCases ?_ ?_ a <;> intro i <;> refine Fin.addCases ?_ ?_ c <;> intro j
  · rw [wickD_LL,star_zero]
  · rw [wickD_LR]; split_ifs <;> simp
  · rw [wickD_RL]; split_ifs <;> simp [star_sub]
  · rw [wickD_RR,star_zero]

theorem wickListContract_star (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d)
    (L:List (WickLabel d)) :
    star (wickListContract b a F L)=wickListContract b a (fun R=>star (F R)) L := by
  unfold wickListContract
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_smul,star_mul,star_pow,show star (-1:ℂ)=-1 by simp]
  rw [wickD_real,mul_comm]

end
end YangEvenCuts
