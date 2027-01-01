import YangEvenCuts.RotationGramSymmetry

namespace YangEvenCuts
open scoped BigOperators

theorem cutCoeff_swap_grades {d h a:ℕ} (f:Form d (h+a)) (K:DetIndex d h) (I:DetIndex d a) :
    cutCoeff (regrade (Nat.add_comm h a) f) I K=(-1:ℂ)^(h*a)*cutCoeff f K I := by
  unfold cutCoeff
  by_cases hKI:Disjoint K.val I.val
  · rw [dif_pos hKI,dif_pos hKI.symm,shuffleSign_swap I.val K.val hKI.symm,I.property,K.property,
      Nat.mul_comm a h,regrade_apply_wedge]
    unfold cutUnion
    have he: (⟨I.val∪K.val, by rw [Finset.card_union_of_disjoint hKI.symm,I.property,K.property]; omega⟩:DetIndex d (h+a))=
      ⟨K.val∪I.val, by rw [Finset.card_union_of_disjoint hKI,K.property,I.property]⟩:=by
      apply Subtype.ext
      exact Finset.union_comm _ _
    rw [he]
    ring
  · rw [dif_neg hKI,dif_neg (fun hh=>hKI hh.symm),mul_zero]

theorem remainingGram_eq_particleGram {d h a:ℕ} (f:Form d (h+a)) (I J:DetIndex d a) :
    remainingGram f I J=pureCutRDM (regrade (Nat.add_comm h a) f) I J := by
  unfold remainingGram pureCutRDM
  apply Finset.sum_congr rfl
  intro K _
  rw [cutCoeff_swap_grades,cutCoeff_swap_grades,star_mul,star_pow,show star (-1:ℂ)=-1 by simp]
  have he:(-1:ℂ)^(h*a)*(-1:ℂ)^(h*a)=1:=by rw [← mul_pow]; norm_num
  calc
    _ = ((-1:ℂ)^(h*a)*(-1:ℂ)^(h*a))*(cutCoeff f K I*star (cutCoeff f K J)) := by rw [he,one_mul]
    _ = _ := by ring

theorem remainingPurity_swap {d h a:ℕ} (f:Form d (h+a)) :
    remainingPurity f=remainingPurity (regrade (Nat.add_comm h a) f) := by
  rw [remainingPurity_eq_left (regrade (Nat.add_comm h a) f)]
  unfold remainingPurity
  simp only [remainingGram_eq_particleGram]

end YangEvenCuts
