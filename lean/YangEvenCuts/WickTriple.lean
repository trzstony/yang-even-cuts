import YangEvenCuts.WickNormalOrder

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickWord_triple (b:ℝ) (a c e:WickLabel d) :
    wickWord b [a,c,e]=wickLetter d a*wickLetter d c*wickLetter d e
      -(wickD b c e) • wickLetter d a-(wickD b a c) • wickLetter d e
      +(wickD b a e) • wickLetter d c := by
  rw [wickWord_cons,wickWord_pair]
  have h:(∑ j:Fin ([c,e]:List (WickLabel d)).length,
       ((-1:ℂ)^j.val*wickD b a ([c,e].get j)) • wickWord b ([c,e].eraseIdx j.val))=
      wickD b a c • wickLetter d e-wickD b a e • wickLetter d c:=by
    change (∑ j:Fin 2,((-1:ℂ)^j.val*wickD b a ([c,e].get j)) • wickWord b ([c,e].eraseIdx j.val))=_
    rw [Fin.sum_univ_two]
    simp [wickWord_single,sub_eq_add_neg]
  rw [h,mul_sub,mul_smul_comm,mul_one,← mul_assoc]
  abel

theorem wickWord_triple_swap_first (b:ℝ) (a c e:WickLabel d) :
    wickWord b [a,c,e]= -wickWord b [c,a,e] := by
  rw [wickWord_triple,wickWord_triple]
  have h:=wickLetter_car b a c
  have he:=congrArg (fun A:WickOp d=>A*wickLetter d e) h
  rw [add_mul,smul_mul_assoc,one_mul,add_smul] at he
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (wickLetter d a*wickLetter d c*wickLetter d e+wickLetter d c*wickLetter d a*wickLetter d e)-
      (wickD b a c • wickLetter d e+wickD b c a • wickLetter d e):=by abel
    _ = 0:=by rw [he,sub_self]

theorem wickWord_triple_swap_last (b:ℝ) (a c e:WickLabel d) :
    wickWord b [a,c,e]= -wickWord b [a,e,c] := by
  rw [wickWord_triple,wickWord_triple]
  have h:=wickLetter_car b c e
  have he:=congrArg (fun A:WickOp d=>wickLetter d a*A) h
  rw [mul_add,mul_smul_comm,mul_one,add_smul] at he
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (wickLetter d a*wickLetter d c*wickLetter d e+wickLetter d a*wickLetter d e*wickLetter d c)-
      (wickD b c e • wickLetter d a+wickD b e c • wickLetter d a):=by abel
    _ = 0:=by rw [mul_assoc,mul_assoc,he,sub_self]

end
end YangEvenCuts
