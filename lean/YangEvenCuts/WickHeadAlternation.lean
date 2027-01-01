import YangEvenCuts.WickListContraction

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickWord_two_heads (b:ℝ) (a c:WickLabel d) (L:List (WickLabel d)) :
    wickWord b (a::c::L)=
      wickLetter d a*wickLetter d c*wickWord b L -
      wickLetter d a*wickListContract b c (wickWord b) L -
      wickD b a c • wickWord b L +
      wickLetter d c*wickListContract b a (wickWord b) L -
      wickListContract b a (wickListContract b c (wickWord b)) L := by
  rw [wickWord_cons_contract,wickWord_cons_contract b c L,wickListContract_cons]
  have he:(fun R=>wickWord b (c::R))=fun R=>wickLetter d c*wickWord b R-wickListContract b c (wickWord b) R:=
    funext (wickWord_cons_contract b c)
  rw [he,wickListContract_sub,wickListContract_mul_left,mul_sub,← mul_assoc]
  abel

theorem wickWord_head_swap (b:ℝ) (a c:WickLabel d) (L:List (WickLabel d)) :
    wickWord b (a::c::L)= -wickWord b (c::a::L) := by
  rw [wickWord_two_heads,wickWord_two_heads,wickListContract_anticommute b a c]
  have h:=congrArg (fun X:WickOp d=>X*wickWord b L) (wickLetter_car b a c)
  rw [add_mul,add_smul,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul] at h
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (wickLetter d a*wickLetter d c*wickWord b L+wickLetter d c*wickLetter d a*wickWord b L)-
      (wickD b a c • wickWord b L+wickD b c a • wickWord b L):=by abel
    _ = 0:=by rw [h,sub_self]

theorem wickWord_head_repeat (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    wickWord b (a::a::L)=0 := by
  have h:=wickWord_head_swap b a a L
  have hh:(2:ℂ) • wickWord b (a::a::L)=0:=by
    rw [two_smul]
    calc
      _ = -wickWord b (a::a::L)+wickWord b (a::a::L):=congrArg (fun t=>t+wickWord b (a::a::L)) h
      _ = 0:=neg_add_cancel _
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

end
end YangEvenCuts
