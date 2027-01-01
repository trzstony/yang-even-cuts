import YangEvenCuts.WickAlternation

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickD_flip (b:ℝ) (a c:WickLabel d) : wickD (1-b) a c=wickD b c a := by
  refine Fin.addCases ?_ ?_ a <;> intro i <;> refine Fin.addCases ?_ ?_ c <;> intro j
  · rw [wickD_LL,wickD_LL]
  · rw [wickD_LR,wickD_RL]
    by_cases h:i=j <;> simp [h,eq_comm,Complex.ofReal_sub]
  · rw [wickD_RL,wickD_LR]
    by_cases h:i=j <;> simp [h,eq_comm,Complex.ofReal_sub]
  · rw [wickD_RR,wickD_RR]

noncomputable def wickGradedComm (a:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) : WickOp d :=
  wickLetter d a*F L-(-1:ℂ)^L.length • (F L*wickLetter d a)

theorem wickGradedComm_contract (b:ℝ) (a c:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickLetter d a*wickListContract b c F L+(-1:ℂ)^L.length • (wickListContract b c F L*wickLetter d a)=
      wickListContract b c (wickGradedComm a F) L := by
  unfold wickListContract wickGradedComm
  rw [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hlen:List.length (L.eraseIdx j.val)+1=L.length:=List.length_eraseIdx_add_one j.isLt
  have he:(-1:ℂ)^L.length= -(-1:ℂ)^(L.eraseIdx j.val).length:=by
    calc
      _ = (-1:ℂ)^((L.eraseIdx j.val).length+1):=congrArg (fun n:ℕ=>(-1:ℂ)^n) hlen.symm
      _ = _:=by rw [pow_succ,mul_neg,mul_one]
  rw [he,mul_smul_comm,smul_mul_assoc,smul_smul,smul_sub,smul_smul,neg_mul,neg_smul]
  rw [mul_comm ((-1:ℂ)^(L.eraseIdx j.val).length)]
  abel

set_option maxHeartbeats 1000000 in
theorem wickGradedComm_word (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    wickGradedComm a (wickWord b) L =
      wickListContract b a (wickWord b) L+wickListContract (1-b) a (wickWord b) L := by
  let N:=L.length
  have h:∀ n:ℕ,∀ L:List (WickLabel d),L.length=n→
      wickGradedComm a (wickWord b) L=wickListContract b a (wickWord b) L+wickListContract (1-b) a (wickWord b) L:=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hL
      cases L with
      | nil => simp [wickGradedComm,wickWord_nil,wickListContract_nil]
      | cons c L =>
        have hshort:L.length<n:=by simp at hL; omega
        have hg:=ih L.length hshort L rfl
        have hd:wickListContract b c (wickGradedComm a (wickWord b)) L=
            wickListContract b c (fun R=>wickListContract b a (wickWord b) R+wickListContract (1-b) a (wickWord b) R) L:=by
          apply wickListContract_congr
          intro j
          have hlen:=List.length_eraseIdx_le L j.val
          exact ih _ (by omega) _ rfl
        rw [wickListContract_add,wickListContract_anticommute b c a] at hd
        -- The mixed covariance case uses the same signed deletion algebra.
        have hmix:=wickListContract_anticommute_mixed b (1-b) c a (wickWord b) L
        rw [hmix] at hd
        unfold wickGradedComm at hg ⊢
        rw [wickWord_cons_contract,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul,mul_sub,sub_mul,smul_sub,sub_neg_eq_add,
          wickListContract_cons,wickListContract_cons]
        have hcar:=congrArg (fun X:WickOp d=>X*wickWord b L) (wickLetter_car b a c)
        rw [add_mul,smul_mul_assoc,one_mul,add_smul] at hcar
        have he:(fun R=>wickWord b (c::R))=fun R=>wickLetter d c*wickWord b R-wickListContract b c (wickWord b) R:=funext (wickWord_cons_contract b c)
        rw [he,wickListContract_sub,wickListContract_sub,wickListContract_mul_left,wickListContract_mul_left,wickD_flip]
        have he' := wickGradedComm_contract b a c (wickWord b) L
        rw [hd] at he'
        have hA:wickLetter d c*(wickLetter d a*wickWord b L)-(-1:ℂ)^L.length • (wickLetter d c*(wickWord b L*wickLetter d a))=
            wickLetter d c*wickListContract b a (wickWord b) L+wickLetter d c*wickListContract (1-b) a (wickWord b) L:=by
          have hh:=congrArg (fun X:WickOp d=>wickLetter d c*X) hg
          simpa only [mul_sub,mul_smul_comm,mul_add] using hh
        calc
          _ = (wickLetter d a*wickLetter d c*wickWord b L+wickLetter d c*wickLetter d a*wickWord b L)-
            (wickLetter d c*(wickLetter d a*wickWord b L)-(-1:ℂ)^L.length • (wickLetter d c*(wickWord b L*wickLetter d a)))-
            (wickLetter d a*wickListContract b c (wickWord b) L+(-1:ℂ)^L.length • (wickListContract b c (wickWord b) L*wickLetter d a)):=by
              simp only [mul_assoc]
              abel
          _ = _:=by
            rw [hcar,hA,he']
            abel

  exact h N L rfl

end
end YangEvenCuts
