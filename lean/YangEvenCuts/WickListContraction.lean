import YangEvenCuts.WickWords

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

/-- Signed deletion sum, applied to any operator-valued word function.
Keeping the function arbitrary permits anticommutation to be proved
by induction on the list, independently of Wick's recursion. -/
noncomputable def wickListContract (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) : WickOp d :=
  ∑ j:Fin L.length, ((-1:ℂ)^j.val*wickD b a (L.get j)) • F (L.eraseIdx j.val)

theorem wickListContract_nil (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d) :
    wickListContract b a F []=0 := by simp [wickListContract]

theorem wickListContract_cons (b:ℝ) (a c:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a F (c::L)=wickD b a c • F L-wickListContract b a (fun R=>F (c::R)) L := by
  unfold wickListContract
  change (∑ j:Fin (L.length+1),((-1:ℂ)^j.val*wickD b a ((c::L).get j)) • F ((c::L).eraseIdx j.val))=_
  rw [Fin.sum_univ_succ]
  simp only [List.length_cons,Fin.val_zero,pow_zero,one_mul,List.get_cons_zero,List.eraseIdx_cons_zero,
    Fin.val_succ,pow_succ,List.get_cons_succ,List.eraseIdx_cons_succ,mul_neg,mul_one,neg_mul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  rfl

theorem wickListContract_add (b:ℝ) (a:WickLabel d) (F G:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (fun R=>F R+G R) L=wickListContract b a F L+wickListContract b a G L := by
  simp only [wickListContract,smul_add,Finset.sum_add_distrib]

theorem wickListContract_sub (b:ℝ) (a:WickLabel d) (F G:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (fun R=>F R-G R) L=wickListContract b a F L-wickListContract b a G L := by
  simp only [wickListContract,smul_sub,Finset.sum_sub_distrib]

theorem wickListContract_smul (b:ℝ) (a:WickLabel d) (c:ℂ) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (fun R=>c • F R) L=c • wickListContract b a F L := by
  unfold wickListContract
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul,smul_smul,mul_comm]

theorem wickListContract_mul_left (b:ℝ) (a:WickLabel d) (X:WickOp d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (fun R=>X*F R) L=X*wickListContract b a F L := by
  unfold wickListContract
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm]

theorem wickListContract_neg (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (fun R=>-F R) L= -wickListContract b a F L := by
  simp only [wickListContract,smul_neg,Finset.sum_neg_distrib]

theorem wickListContract_congr (b:ℝ) (a:WickLabel d) (F G:List (WickLabel d)→WickOp d) (L:List (WickLabel d))
    (h:∀ j:Fin L.length,F (L.eraseIdx j.val)=G (L.eraseIdx j.val)) :
    wickListContract b a F L=wickListContract b a G L := by
  unfold wickListContract
  apply Finset.sum_congr rfl
  intro j _
  rw [h]

theorem wickListContract_anticommute_mixed (b b':ℝ) (a c:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (wickListContract b' c F) L= -wickListContract b' c (wickListContract b a F) L := by
  induction L generalizing F with
  | nil => rw [wickListContract_nil,wickListContract_nil,neg_zero]
  | cons e L ih =>
    rw [wickListContract_cons,wickListContract_cons]
    have h₁:(fun R=>wickListContract b' c F (e::R))=
      fun R=>wickD b' c e • F R-wickListContract b' c (fun T=>F (e::T)) R:=funext (wickListContract_cons b' c e F)
    have h₂:(fun R=>wickListContract b a F (e::R))=
      fun R=>wickD b a e • F R-wickListContract b a (fun T=>F (e::T)) R:=funext (wickListContract_cons b a e F)
    rw [h₁,h₂,wickListContract_sub,wickListContract_sub,wickListContract_smul,wickListContract_smul,ih (fun T=>F (e::T))]
    abel

theorem wickListContract_anticommute (b:ℝ) (a c:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (wickListContract b c F) L= -wickListContract b c (wickListContract b a F) L :=
  wickListContract_anticommute_mixed b b a c F L

theorem wickWord_cons_contract (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    wickWord b (a::L)=wickLetter d a*wickWord b L-wickListContract b a (wickWord b) L:=wickWord_cons b a L

end
end YangEvenCuts
