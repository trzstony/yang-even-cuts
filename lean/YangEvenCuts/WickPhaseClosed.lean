import YangEvenCuts.WickSubsetPhase
import Mathlib.Data.Nat.Choose.Basic

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

/-- Number of unselected letters preceding selected letters (the sign
of moving precisely the selected left labels to the front). -/
def wickLeftPhase (I:Finset (WickLabel d)) : List (WickLabel d)→ℕ
  | []=>0
  | a::L=>if a∈I then wickLeftPhase I L else (L.filter (·∈I)).length+wickLeftPhase I L

theorem wick_filter_length (I:Finset (WickLabel d)) (L:List (WickLabel d)) :
    (L.filter (·∈I)).length+(L.filter (·∉I)).length=L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp at ih
    by_cases ha:a∈I <;> simp [List.filter_cons,ha] <;> omega

theorem wickPhase_closed (I:Finset (WickLabel d)) (L:List (WickLabel d)) :
    wickSubsetPhase I L+wickLeftPhase I L =
      (L.filter (·∈I)).length*(L.filter (·∉I)).length+
        ((L.filter (·∈I)).length).choose 2 := by
  induction L with
  | nil => simp [wickSubsetPhase,wickLeftPhase]
  | cons a L ih =>
    simp at ih
    have hlen := wick_filter_length I L
    simp at hlen
    by_cases ha:a∈I
    · rw [wickSubsetPhase,wickLeftPhase,if_pos ha,if_pos ha]
      simp [List.filter_cons,ha,Nat.choose_succ_succ,Nat.choose_one_right]
      rw [←hlen]
      nlinarith
    · rw [wickSubsetPhase,wickLeftPhase,if_neg ha,if_neg ha]
      simp [List.filter_cons,ha]
      nlinarith

theorem wickPhase_sign (I:Finset (WickLabel d)) (L:List (WickLabel d)) :
    (-1:ℂ)^wickSubsetPhase I L =
      (-1:ℂ)^((L.filter (·∈I)).length*(L.filter (·∉I)).length+
        ((L.filter (·∈I)).length).choose 2) * (-1:ℂ)^wickLeftPhase I L := by
  rw [←wickPhase_closed,pow_add,mul_assoc,←pow_add,←two_mul,pow_mul]
  norm_num

end
end YangEvenCuts
