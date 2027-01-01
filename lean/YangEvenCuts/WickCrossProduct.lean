import YangEvenCuts.WickCrossDerivatives
import YangEvenCuts.WickRightRecurrence

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickListContract_mul_right (b:ℝ) (a:WickLabel d) (A:WickOp d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (fun R=>F R*A) L=wickListContract b a F L*A := by
  unfold wickListContract
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc]

set_option maxHeartbeats 1000000 in
theorem wickWord_cross_product (b:ℝ) (L R:List (WickLabel d)) :
    wickWord b L*wickWord b R=wickCross b (fun X Y=>wickWord b (X++Y)) L R := by
  let N:=L.length
  have h:∀ n:ℕ,∀ L R:List (WickLabel d),L.length=n→
    wickWord b L*wickWord b R=wickCross b (fun X Y=>wickWord b (X++Y)) L R:=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L R hn
      cases L with
      | nil => rw [wickWord_nil,one_mul,wickCross_nil,List.nil_append]
      | cons a L =>
        let F:WickBifunction d:=fun X Y=>wickWord b (X++Y)
        have hshort:L.length<n:=by simp at hn; omega
        have hp:=ih L.length hshort L R rfl
        have hC:wickListContract b a (fun X=>wickWord b X*wickWord b R) L=
          wickListContract b a (fun X=>wickCross b F X R) L:=by
          apply wickListContract_congr
          intro j
          have hlen:=List.length_eraseIdx_le L j.val
          exact ih _ (by omega) _ _ rfl
        have hcl:=wickCross_contract_left b b a F L R
        have hcr:=wickCross_contract_right b b a F L R
        have he:(fun X Y=>wickLetter d a*F X Y)=fun X Y=>F (a::X) Y+
          wickListContract b a (fun X'=>F X' Y) X+
          (-1:ℂ)^X.length • wickListContract b a (F X) Y:=by
          funext X Y
          have hh:=wickWord_cons_contract b a (X++Y)
          rw [wickListContract_append] at hh
          unfold F
          rw [List.cons_append]
          rw [hh]
          abel
        change wickWord b (a::L)*wickWord b R=wickCross b F (a::L) R
        rw [wickWord_cons_contract,sub_mul,mul_assoc,hp,← wickListContract_mul_right,hC,← hcl,
          ← wickCross_mul_left,he,wickCross_add,wickCross_add,hcr,wickCross_cons]
        abel
  exact h N L R rfl

end
end YangEvenCuts
