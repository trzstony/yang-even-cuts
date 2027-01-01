import YangEvenCuts.WickOddOneIndex
import YangEvenCuts.WickOddInverse

namespace YangEvenCuts
open scoped BigOperators
section
variable {d a J:ℕ}
attribute [local irreducible] wickFock gradeEmbed

theorem wickInverse_expect_group_bound (b B:ℝ) (hB:0<B) (hJ:1≤J)
    (ξ:Reused.Fk (Fin d)) (v u:Form (d+d) a)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),wickInverseTerm b a (gradeEmbed v) (gradeEmbed u) K)‖≤
      ∑ h∈Finset.Icc 1 a,(wickT B J (a-h))^2*wickLossCost (-1) b a h (gradeEmbed v) (gradeEmbed u) := by
  rw [wickInverseTerm_group,map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  have hmem:=Finset.mem_Icc.mp hh
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  rw [wickLossCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro K _
  have hk:K.val.card≤a:=by rw [K.property]; exact hmem.2
  have hlt:a-K.val.card≤a-1:=by rw [K.property]; omega
  have H:=wickInverseTerm_expect_bound b B hB hJ ξ v u K.val hk hlt
    (fun k hk=>hprev k (by omega))
  rw [K.property] at H
  exact H

theorem wickOddOneInverse_expect_bound (b B:ℝ) (hB:0<B) (hJ:1≤J)
    (ξ:Reused.Fk (Fin d)) (v:Form (d+d) a) (ha:Odd a)
    (hprev:∀ k<a,∀ w:Form (d+d) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B J k*‖gradeEmbed w‖) :
    ‖wickExpectation ξ (wickOddOneInverse b a (gradeEmbed v))‖≤
      ∑ h∈Finset.Icc 1 (a-1),(wickT B J (a-1-h))^2*wickOddOneCost b a h (gradeEmbed v) := by
  unfold wickOddOneInverse
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  have hterm (t:WickLabel d) :
    ‖wickExpectation ξ (∑ K∈Finset.univ.erase (∅:Finset (WickLabel d)),
      wickInverseTerm b (a-1) (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v)) K)‖≤
      ∑ h∈Finset.Icc 1 (a-1),(wickT B J (a-1-h))^2*
        wickLossCost (-1) b (a-1) h (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v)) := by
    obtain ⟨k,hk⟩:=ha
    obtain ⟨x,hx⟩:=wickAnn_grade_pred v (by omega) t
    obtain ⟨y,hy⟩:=wickSharp_grade x
    rw [hx,hy]
    exact wickInverse_expect_group_bound b B hB hJ ξ y x (fun k hk'=>hprev k (by omega))
  calc
    _ ≤ ∑ t:WickLabel d,∑ h∈Finset.Icc 1 (a-1),(wickT B J (a-1-h))^2*
        wickLossCost (-1) b (a-1) h (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v)) := by
      apply Finset.sum_le_sum
      intro t _
      exact hterm t
    _ = _:=by rw [Finset.sum_comm]; simp_rw [←Finset.mul_sum,wickOddOneCost]

end
end YangEvenCuts
