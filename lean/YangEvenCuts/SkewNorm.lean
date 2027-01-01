import YangEvenCuts.SkewFrame
import YangEvenCuts.CutFactor

/-! Compare skew coefficients and normalized two-particle tensors. This
gives the exact Frobenius-to-exterior metric factor, not a norm convention
assumed by the normal form. -/
namespace YangEvenCuts
open scoped BigOperators

theorem singleton_cutCoeff {d : ℕ} (w : Form d 2) (i j : Fin d) :
    cutCoeff w (singletonIndex i) (singletonIndex j) = skewOfForm w i j := by
  rcases lt_trichotomy i j with h|h|h
  · have hd : Disjoint (singletonIndex i).val (singletonIndex j).val := by
      simp [singletonIndex,h.ne]
    unfold cutCoeff
    rw [dif_pos hd]
    have he : cutUnion ⟨(singletonIndex i,singletonIndex j),hd⟩ = twoIndex i j h.ne := by
      apply Subtype.ext
      simp [cutUnion,singletonIndex,twoIndex]
    rw [he]
    simp [skewOfForm,h,singletonIndex,shuffleSign,Finset.filter_singleton,not_lt_of_ge h.le]
  · subst j
    simp [cutCoeff,skewOfForm,singletonIndex]
  · have hd : Disjoint (singletonIndex i).val (singletonIndex j).val := by
      simp [singletonIndex,h.ne.symm]
    unfold cutCoeff
    rw [dif_pos hd]
    have he : cutUnion ⟨(singletonIndex i,singletonIndex j),hd⟩ = twoIndex j i h.ne := by
      apply Subtype.ext
      simp [cutUnion,singletonIndex,twoIndex,Finset.pair_comm]
    rw [he]
    simp [skewOfForm,h,h.not_gt,singletonIndex,shuffleSign,Finset.filter_singleton,h]

theorem skewNormSq {d : ℕ} (w : Form d 2) :
    ∑ i : Fin d, ∑ j : Fin d, ‖skewOfForm w i j‖^2 = 2 * normSq w := by
  have h := cutCoeff_total_normSq (k:=1) (l:=1) w
  norm_num at h
  rw [← (singletonEquiv d).sum_comp] at h
  have H (i : Fin d) : (∑ J : DetIndex d 1, ‖cutCoeff w (singletonIndex i) J‖^2) =
      ∑ j : Fin d, ‖skewOfForm w i j‖^2 := by
    rw [← (singletonEquiv d).sum_comp]
    change (∑ j : Fin d, ‖cutCoeff w (singletonIndex i) (singletonIndex j)‖^2) = _
    simp only [singleton_cutCoeff]
  change (∑ i : Fin d, ∑ J : DetIndex d 1, ‖cutCoeff w (singletonIndex i) J‖^2) = _ at h
  simpa only [H] using h

#print axioms skewNormSq
end YangEvenCuts
