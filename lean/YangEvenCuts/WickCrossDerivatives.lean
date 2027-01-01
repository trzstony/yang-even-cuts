import YangEvenCuts.WickCrossMatching

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickListContract_separate (b b':ℝ) (a c:WickLabel d) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickListContract b c (fun Y=>wickListContract b' a (fun X=>F X Y) L) R=
      wickListContract b' a (fun X=>wickListContract b c (F X) R) L := by
  unfold wickListContract
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem wickListContract_length_sign (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (fun X=>(-1:ℂ)^X.length • F X) L=
      -((-1:ℂ)^L.length • wickListContract b a F L) := by
  rw [← wickListContract_smul,← wickListContract_neg]
  -- move the scalar sign to the erased word
  apply wickListContract_congr
  intro j
  have hlen:=List.length_eraseIdx_add_one j.isLt
  have he:(-1:ℂ)^L.length= -(-1:ℂ)^(L.eraseIdx j.val).length:=by
    calc
      _ = (-1:ℂ)^((L.eraseIdx j.val).length+1):=congrArg (fun n:ℕ=>(-1:ℂ)^n) hlen.symm
      _ = _:=by rw [pow_succ,mul_neg,mul_one]
  rw [he,neg_smul,neg_neg]

set_option maxHeartbeats 1000000 in
theorem wickCross_contract_left (b b':ℝ) (a:WickLabel d) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCross b (fun X Y=>wickListContract b' a (fun X'=>F X' Y) X) L R=
      wickListContract b' a (fun X=>wickCross b F X R) L := by
  induction L generalizing F R with
  | nil => rw [wickCross_nil,wickListContract_nil,wickListContract_nil]
  | cons c L ih =>
    rw [wickCross_cons,wickListContract_cons]
    have hf:(fun X Y=>wickListContract b' a (fun X'=>F X' Y) (c::X))=
      fun X Y=>wickD b' a c • F X Y-wickListContract b' a (fun X'=>F (c::X') Y) X:=by
        funext X Y
        exact wickListContract_cons b' a c (fun X'=>F X' Y) X
    rw [hf,wickCross_sub,wickCross_smul,ih (fun X Y=>F (c::X) Y)]
    have he:(fun Y=>wickCross b (fun X Y=>wickListContract b' a (fun X'=>F X' Y) X) L Y)=
        fun Y=>wickListContract b' a (fun X=>wickCross b F X Y) L:=funext (ih F)
    rw [he,wickListContract_separate]
    have hF:(fun X=>wickCross b F (c::X) R)=fun X=>wickCross b (fun X' Y=>F (c::X') Y) X R+
          (-1:ℂ)^X.length • wickListContract b c (fun Y=>wickCross b F X Y) R:=funext (fun X=>wickCross_cons b F c X R)
    rw [hF,wickListContract_add,wickListContract_length_sign]
    abel

set_option maxHeartbeats 1000000 in
theorem wickCross_contract_right (b b':ℝ) (a:WickLabel d) (F:WickBifunction d) (L R:List (WickLabel d)) :
    wickCross b (fun X Y=>(-1:ℂ)^X.length • wickListContract b' a (F X) Y) L R=
      (-1:ℂ)^L.length • wickListContract b' a (fun Y=>wickCross b F L Y) R := by
  induction L generalizing F R with
  | nil => simp [wickCross_nil]
  | cons c L ih =>
    rw [wickCross_cons,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]
    have he:(fun X Y=>(-1:ℂ)^(c::X).length • wickListContract b' a (F (c::X)) Y)=
      fun X Y=> -((-1:ℂ)^X.length • wickListContract b' a (F (c::X)) Y):=by
        funext X Y
        rw [List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]
    rw [he,wickCross_neg,ih (fun X Y=>F (c::X) Y)]
    have h₁:(fun Y=>wickCross b (fun X Y=>(-1:ℂ)^X.length • wickListContract b' a (F X) Y) L Y)=
      fun Y=>(-1:ℂ)^L.length • wickListContract b' a (fun Y=>wickCross b F L Y) Y:=funext (ih F)
    rw [h₁,wickListContract_smul,smul_smul,← mul_pow]
    norm_num
    have h₂:(fun Y=>wickCross b F (c::L) Y)=fun Y=>wickCross b (fun X Y=>F (c::X) Y) L Y+
        (-1:ℂ)^L.length • wickListContract b c (fun Y=>wickCross b F L Y) Y:=funext (wickCross_cons b F c L)
    rw [h₂,wickListContract_add,wickListContract_smul,smul_add,smul_smul,← mul_pow,
      wickListContract_anticommute_mixed b b' c a]
    norm_num
    abel

end
end YangEvenCuts
