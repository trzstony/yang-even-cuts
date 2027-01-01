import YangEvenCuts.WickGradedComm
import YangEvenCuts.WickMove
import YangEvenCuts.WickContractionAppend

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickWord_snoc (b:ℝ) (a:WickLabel d) (L:List (WickLabel d)) :
    wickWord b (L++[a])=wickWord b L*wickLetter d a+
      (-1:ℂ)^L.length • wickListContract (1-b) a (wickWord b) L := by
  rw [wickWord_move_last,wickWord_cons_contract,smul_sub]
  have h:=wickGradedComm_word b a L
  unfold wickGradedComm at h
  have hh:wickLetter d a*wickWord b L-wickListContract b a (wickWord b) L=
      (-1:ℂ)^L.length • (wickWord b L*wickLetter d a)+wickListContract (1-b) a (wickWord b) L:=by
    calc
      _ = wickGradedComm a (wickWord b) L+(-1:ℂ)^L.length • (wickWord b L*wickLetter d a)-wickListContract b a (wickWord b) L:=by unfold wickGradedComm; abel
      _ = _:=by unfold wickGradedComm; rw [h]; abel
  rw [← smul_sub,hh,smul_add,smul_smul,← mul_pow]
  norm_num

noncomputable def wickSharpWord (L:List (WickLabel d)) : List (WickLabel d) :=
  (L.map (wickPartner d)).reverse

theorem wickSharpWord_cons (a:WickLabel d) (L:List (WickLabel d)) :
    wickSharpWord (a::L)=wickSharpWord L++[wickPartner d a]:=by simp [wickSharpWord]

theorem wickSharpWord_length (L:List (WickLabel d)) : (wickSharpWord L).length=L.length:=by simp [wickSharpWord]

theorem wickD_sharp_flip (b:ℝ) (a c:WickLabel d) :
    wickD b a c=wickD (1-b) (wickPartner d a) (wickPartner d c) := by
  rw [wickD_flip,← wickD_star_partner]
  exact (wickD_real b a c).symm

/-- Reflection reindexes the signed deletion sum without constructing
a permutation of the positions: append recurrence proves it by induction. -/
theorem wickListContract_sharp (b:ℝ) (a:WickLabel d) (F:List (WickLabel d)→WickOp d) (L:List (WickLabel d)) :
    wickListContract b a (fun R=>F (wickSharpWord R)) L=
      -((-1:ℂ)^L.length • wickListContract (1-b) (wickPartner d a) F (wickSharpWord L)) := by
  induction L generalizing F with
  | nil => simp [wickSharpWord,wickListContract_nil]
  | cons c L ih =>
    rw [wickListContract_cons,wickSharpWord_cons,wickListContract_snoc,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul,neg_neg]
    have he:(fun R=>F (wickSharpWord (c::R)))=fun R=>F (wickSharpWord R++[wickPartner d c]):=funext (fun R=>congrArg F (wickSharpWord_cons c R))
    rw [he,ih (fun R=>F (R++[wickPartner d c])),wickSharpWord_length,← wickD_sharp_flip,
      smul_add,smul_smul,← mul_assoc,← mul_pow]
    norm_num
    abel

theorem wickWord_star (b:ℝ) (L:List (WickLabel d)) :
    star (wickWord b L)=wickWord b (wickSharpWord L) := by
  let N:=L.length
  have hh:∀ n:ℕ,∀ L:List (WickLabel d),L.length=n→star (wickWord b L)=wickWord b (wickSharpWord L):=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hL
      cases L with
      | nil => simp [wickWord_nil,wickSharpWord]
      | cons a L =>
        have hshort:L.length<n:=by simp at hL; omega
        rw [wickWord_cons_contract,star_sub,star_mul,wickLetter_star,ih L.length hshort L rfl,
          wickListContract_star,wickSharpWord_cons,wickWord_snoc,wickSharpWord_length]
        have he:wickListContract b a (fun R=>star (wickWord b R)) L=
          wickListContract b a (fun R=>wickWord b (wickSharpWord R)) L:=by
          apply wickListContract_congr
          intro j
          have hlen:=List.length_eraseIdx_le L j.val
          exact ih _ (by omega) _ rfl
        rw [he,wickListContract_sharp,sub_neg_eq_add]
  exact hh N L rfl

end
end YangEvenCuts
