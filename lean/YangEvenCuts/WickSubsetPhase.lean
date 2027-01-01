import YangEvenCuts.WickCrossSubsets

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickMultiDelete (b:ℝ) (A:List (WickLabel d))
    (F:List (WickLabel d)→WickOp d) (R:List (WickLabel d)) : WickOp d :=
  match A with
  | []=>F R
  | a::A=>wickListContract b a (wickMultiDelete b A F) R

def wickSubsetPhase (I:Finset (WickLabel d)) : List (WickLabel d)→ℕ
  | []=>0
  | a::L=>if a∈I then L.length+wickSubsetPhase I L else wickSubsetPhase I L

/-- Exact subset coefficient: the sign counts all crossings at the instant
each matched left letter is removed. The selected letters are in original
order, so nested deletion forces their partners without any factorial. -/
theorem wickSubsetTerm_phase (s:ℂ) (b:ℝ) (F:WickBifunction d) (L R:List (WickLabel d))
    (I:Finset (WickLabel d)) :
    wickSubsetTerm s b F L I R=
      (s^(L.filter (·∈I)).length*(-1:ℂ)^wickSubsetPhase I L) •
        wickMultiDelete b (L.filter (·∈I)) (F (L.filter (·∉I))) R := by
  induction L generalizing F R with
  | nil => simp [wickSubsetTerm,wickSubsetPhase,wickMultiDelete]
  | cons a L ih =>
    by_cases ha:a∈I
    · rw [wickSubsetTerm,wickSubsetPhase,if_pos ha,if_pos ha]
      simp only [List.filter_cons,decide_eq_true_eq.mpr ha,if_true,decide_eq_false_iff_not.mpr (not_not.mpr ha),if_false,
        List.length_cons,wickMultiDelete]
      have he:(fun Y=>wickSubsetTerm s b F L I Y)=fun Y=>
          (s^(L.filter (·∈I)).length*(-1:ℂ)^wickSubsetPhase I L) •
            wickMultiDelete b (L.filter (·∈I)) (F (L.filter (·∉I))) Y:=funext (ih F)
      rw [he,wickListContract_smul,smul_smul,pow_succ,pow_add]
      congr 1
      ring
    · rw [wickSubsetTerm,wickSubsetPhase,if_neg ha,if_neg ha]
      simpa [List.filter_cons,ha] using ih (fun X Y=>F (a::X) Y) R

theorem wick_subset_count (L:List (WickLabel d)) (hn:L.Nodup) (h:ℕ) :
    (L.toFinset.powersetCard h).card=L.length.choose h := by
  rw [Finset.card_powersetCard,List.toFinset_card_of_nodup hn]

end
end YangEvenCuts
