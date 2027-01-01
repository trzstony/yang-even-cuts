import YangEvenCuts.MajoranaCAR
import Mathlib.Data.Finset.Sort

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def majoranaWord (L:List (Fin (d+d))) : MajoranaOp d := (L.map (majorana d)).prod

@[simp] theorem majoranaWord_nil : majoranaWord ([]:List (Fin (d+d)))=1:=rfl
@[simp] theorem majoranaWord_cons (i:Fin (d+d)) (L:List (Fin (d+d))) :
    majoranaWord (i::L)=majorana d i*majoranaWord L:=rfl

theorem majoranaWord_unitary (L:List (Fin (d+d))) :
    star (majoranaWord L)*majoranaWord L=1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [majoranaWord_cons,star_mul,majorana_star]
    calc
      _ = star (majoranaWord L)*(majorana d i*majorana d i)*majoranaWord L:=by noncomm_ring
      _ = _ :=by rw [majorana_sq,mul_one,ih]

theorem majoranaWord_move (i:Fin (d+d)) (L:List (Fin (d+d))) :
    majorana d i*majoranaWord L=
      (-1:ℂ)^((L.filter (·≠i)).length) • (majoranaWord L*majorana d i) := by
  classical
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [majoranaWord_cons]
    by_cases h:j=i
    · subst j
      simp only [List.filter_cons,decide_eq_true_eq,ne_eq,not_true_eq_false,if_false]
      calc
        _ = majorana d i*(majorana d i*majoranaWord L):=rfl
        _ = majorana d i*((-1:ℂ)^((L.filter (·≠i)).length) • (majoranaWord L*majorana d i)):=by rw [← ih]
        _ = _ :=by rw [mul_smul_comm,mul_assoc]
    · have hh:i≠j:=Ne.symm h
      simp only [List.filter_cons,decide_eq_true_eq,h,if_true,List.length_cons,pow_succ]
      calc
        _ = (majorana d i*majorana d j)*majoranaWord L:=by rw [mul_assoc]
        _ = -(majorana d j*(majorana d i*majoranaWord L)):=by rw [majorana_anti i j hh,neg_mul,mul_assoc]
        _ = _ :=by rw [ih,mul_smul_comm,← mul_assoc,if_pos h,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]

def reversalExponent : ℕ→ℕ
  | 0=>0
  | n+1=>n+reversalExponent n

theorem majoranaWord_star (L:List (Fin (d+d))) (hn:L.Nodup) :
    star (majoranaWord L)=(-1:ℂ)^(reversalExponent L.length) • majoranaWord L := by
  induction L with
  | nil => simp [reversalExponent]
  | cons i L ih =>
    obtain ⟨hnot,hnd⟩:=List.nodup_cons.mp hn
    have hf:L.filter (·≠i)=L:=List.filter_eq_self.mpr (fun j hj=>by
      have h:j≠i:=fun e=>hnot (e ▸ hj)
      simp [h])
    have hm:=majoranaWord_move i L
    rw [hf] at hm
    have hmove:majoranaWord L*majorana d i=(-1:ℂ)^L.length • (majorana d i*majoranaWord L):=by
      rw [hm,smul_smul,← mul_pow]; norm_num
    rw [majoranaWord_cons,star_mul,majorana_star,ih hnd,smul_mul_assoc,hmove,smul_smul]
    simp [reversalExponent,pow_add,mul_comm]

theorem reversalExponent_even_sign (n:ℕ) :
    (-1:ℂ)^(reversalExponent (2*n))=(-1:ℂ)^n := by
  induction n with
  | zero => simp [reversalExponent]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,reversalExponent,reversalExponent,pow_add,pow_add,pow_add,ih]
    rw [pow_mul]
    simp [pow_succ,mul_comm]

noncomputable def majoranaMonomial (S:Finset (Fin (d+d))) : MajoranaOp d :=
  majoranaWord (S.sort (·≤·))

theorem majoranaMonomial_unitary (S:Finset (Fin (d+d))) :
    star (majoranaMonomial S)*majoranaMonomial S=1:=majoranaWord_unitary _

theorem majoranaMonomial_star_even (S:Finset (Fin (d+d))) (h:Even S.card) :
    star (majoranaMonomial S)=(-1:ℂ)^(S.card/2) • majoranaMonomial S := by
  unfold majoranaMonomial
  rw [majoranaWord_star _ (Finset.sort_nodup _ _),Finset.length_sort]
  obtain ⟨n,hn⟩:=h
  rw [show S.card=2*n by omega,reversalExponent_even_sign,show 2*n/2=n by omega]

end
end YangEvenCuts
