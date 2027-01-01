import YangEvenCuts.ExchangeShuffleSign
import Mathlib.Data.Nat.Choose.Basic

namespace YangEvenCuts
open scoped BigOperators

theorem shuffleSign_self_choose {d:ℕ} (M:Finset (Fin d)) :
    shuffleSign M M=(-1:ℂ)^(M.card.choose 2) := by
  induction M using Finset.induction_on with
  | empty => simp [shuffleSign]
  | insert i M hi ih =>
    have hd:Disjoint ({i}:Finset (Fin d)) M := by simp [hi]
    rw [show insert i M={i}∪M by simp,
      shuffleSign_union_left _ _ _ hd,shuffleSign_union_right _ _ _ hd,
      shuffleSign_union_right _ _ _ hd]
    rw [show shuffleSign ({i}:Finset (Fin d)) {i}=1 by rw [singleton_shuffleSign]; simp [occSign,Finset.filter_singleton],one_mul]
    rw [← mul_assoc,shuffleSign_swap_mul _ _ hd,ih,Finset.card_singleton,one_mul,
      ← pow_add,Finset.card_union_of_disjoint hd,Finset.card_singleton,Nat.add_comm 1 M.card,
      Nat.choose_succ_succ',Nat.choose_one_right]

theorem neg_one_even_choose_add (j:ℕ) : (-1:ℂ)^((2*j).choose 2+j)=1 := by
  have he : (2*j).choose 2+j=2*(j*j) := by
    cases j with
    | zero => decide
    | succ j =>
      rw [Nat.choose_two_right]
      have h : 2*(j+1)*(2*(j+1)-1)=2*((j+1)*(2*(j+1)-1)) := by ring
      rw [h,Nat.mul_div_cancel_left _ (by decide : 0<2)]
      have ht:2*(j+1)-1=2*j+1 := by omega
      rw [ht]
      ring
  rw [he,pow_mul]
  norm_num

/-- On an equal-bidegree return there are equally many transfers
in either direction.  The internal switch crossing and the rotation
minus signs cancel exactly.  Thus only the reversed stationary/switch
shuffle survives, and it equals the contraction shuffle. -/
theorem exchangeReturn_sign {d:ℕ} (A M:Finset (Fin d)) (j:ℕ)
    (h:Disjoint A M) (hm:M.card=2*j) :
    (-1:ℂ)^j*shuffleSign M M*shuffleSign M A=shuffleSign A M := by
  have h₁ : (-1:ℂ)^j*shuffleSign M M=1 := by
    rw [shuffleSign_self_choose,hm,← pow_add,Nat.add_comm,neg_one_even_choose_add]
  have h₂ : (-1:ℂ)^(A.card*M.card)=1 := by
    rw [hm,show A.card*(2*j)=2*(A.card*j) by ring,pow_mul]
    norm_num
  rw [h₁,one_mul,shuffleSign_swap A M h,h₂,one_mul]

theorem equal_card_switch_count {d:ℕ} (S T:Finset (Fin d)) (h:S.card=T.card) :
    ((S\T)∪(T\S)).card=2*(S\T).card := by
  have hd:Disjoint (S\T) (T\S) := Finset.disjoint_left.mpr
    (fun i h₁ h₂=>(Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1)
  rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff_comm h]
  omega

theorem actual_exchange_return_sign {d:ℕ} (K L S T:Finset (Fin d))
    (hKS:Disjoint K S) (hKT:Disjoint K T)
    (hLS:Disjoint L S) (hLT:Disjoint L T) (h:S.card=T.card) :
    (-1:ℂ)^(S\T).card*shuffleSign ((S\T)∪(T\S)) ((S\T)∪(T\S))*
      shuffleSign ((S\T)∪(T\S)) ((K\L)∪(L\K)) =
      removalPairSign K S T*removalPairSign L S T := by
  rw [removalPairSigns_symmDiff]
  apply exchangeReturn_sign
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    rw [Finset.mem_union] at hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact Finset.disjoint_left.mp hKS (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1
    · exact Finset.disjoint_left.mp hKT (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1
    · exact Finset.disjoint_left.mp hLS (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1
    · exact Finset.disjoint_left.mp hLT (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1
  · exact equal_card_switch_count S T h

end YangEvenCuts
