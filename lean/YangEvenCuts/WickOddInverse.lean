import YangEvenCuts.WickOddSplit

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickInverse_nonempty (b:ℝ) {a:ℕ} (v:Form (d+d) a) (u:Reused.Fk (WickLabel d)) :
    wickFock b (wedgeFock (gradeEmbed v) u)=
      wickFock b (gradeEmbed v)*wickFock b u+
      ∑ K∈(Finset.univ.erase (∅:Finset (WickLabel d))),wickClosedWeight (-1) b a K •
        (wickFock b (wickLeftResidual K (gradeEmbed v))*wickFock b (wickRightResidual K u)) := by
  rw [wickInverse_exact]
  let F:=fun K:Finset (WickLabel d)=>wickClosedWeight (-1) b a K •
        (wickFock b (wickLeftResidual K (gradeEmbed v))*wickFock b (wickRightResidual K u))
  change (∑ K:Finset (WickLabel d),F K)=_
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ (∅:Finset (WickLabel d)))]
  simp [F,wickClosedWeight,wickDeleteWeight,wickLeftResidual,wickRightResidual,wickOrderedAnn]

noncomputable def wickOddOneInverse (b:ℝ) (a:ℕ) (v:Reused.Fk (WickLabel d)) : WickOp d :=
  ∑ t:WickLabel d,∑ K∈(Finset.univ.erase (∅:Finset (WickLabel d))),
    wickClosedWeight (-1) b (a-1) K •
      (wickFock b (wickLeftResidual K (wickSharp (Reused.ann t v))) *
        wickFock b (wickRightResidual K (Reused.ann t v)))

theorem wickOdd_one_inverse (b:ℝ) {a:ℕ} (v:Form (d+d) a) (ha:Odd a) :
    (∑ t:WickLabel d,wickFock b (wedgeFock
        (wickSharp (Reused.ann t (gradeEmbed v))) (Reused.ann t (gradeEmbed v))))=
      (∑ t:WickLabel d,star (wickFock b (Reused.ann t (gradeEmbed v))) *
        wickFock b (Reused.ann t (gradeEmbed v)))+wickOddOneInverse b a (gradeEmbed v) := by
  rw [wickOddOneInverse,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨k,hk⟩:=ha
  obtain ⟨x,hx⟩:=wickAnn_grade_pred v (by omega) t
  obtain ⟨y,hy⟩:=wickSharp_grade x
  rw [hx,hy,←wickSharp_map,hy,wickInverse_nonempty]

theorem wick_odd_anticommutator (b:ℝ) {a:ℕ} (v w:Form (d+d) a) (ha:Odd a)
    (hw:gradeEmbed w=wickSharp (gradeEmbed v)) :
    star (wickFock b (gradeEmbed v))*wickFock b (gradeEmbed v)+
    wickFock b (gradeEmbed v)*star (wickFock b (gradeEmbed v))=
      (∑ t:WickLabel d,star (wickFock b (Reused.ann t (gradeEmbed v))) *
        wickFock b (Reused.ann t (gradeEmbed v)))+
      (wickOddOneInverse b a (gradeEmbed v)+wickOddHigh b v w) := by
  rw [wickOdd_anticomm_first b v w ha hw,wickOdd_one_inverse b v ha]
  abel

end
end YangEvenCuts
