import YangEvenCuts.WickLossIndex
import YangEvenCuts.WickDoubleResidual

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickDoubleTerm_loss_sum (b:ℝ) {a c:ℕ} (v:Form (d+d) a) (u:Form (d+d) c) :
    (∑ I∈(Finset.univ.erase (∅:Finset (WickLabel d))),∑ K:Finset (WickLabel d),
      wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K)=
    ∑ x:WickLossIndex d a c,wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u)
      (wickLossIndex_pair x).1 (wickLossIndex_pair x).2 := by
  classical
  rw [←wickLossIndex_sum]
  let S:Finset (Finset (WickLabel d)×Finset (WickLabel d)):=
    (Finset.univ.erase (∅:Finset (WickLabel d))).product Finset.univ
  let F:=fun p:Finset (WickLabel d)×Finset (WickLabel d)=>wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) p.1 p.2
  have he:wickLossPairs d a c=S.filter (fun p=>p.1.card+p.2.card≤min a c):=by
    ext p
    simp [wickLossPairs,S,Finset.nonempty_iff_ne_empty]
  rw [he]
  change (∑ I∈Finset.univ.erase (∅:Finset (WickLabel d)),∑ K:Finset (WickLabel d),F (I,K))=∑ p∈S.filter (fun p=>p.1.card+p.2.card≤min a c),F p
  have hs:(∑ p∈S,F p)=∑ I∈Finset.univ.erase (∅:Finset (WickLabel d)),∑ K:Finset (WickLabel d),F (I,K):=Finset.sum_product _ _ _
  rw [←hs]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp:p.1.card+p.2.card≤min a c
  · simp [hp]
  · rw [if_neg hp]
    exact wickDoubleTerm_excess b v u p.1 p.2 (by omega)

theorem wickCommutator_loss_sum (b:ℝ) {a c:ℕ} (v:Form (d+d) a) (u:Form (d+d) c)
    (he:Even a) :
    wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)-
      wickFock b (gradeEmbed u)*wickFock b (gradeEmbed v)=
    (∑ x:WickLossIndex d a c,wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u)
      (wickLossIndex_pair x).1 (wickLossIndex_pair x).2)-
    (∑ x:WickLossIndex d c a,wickDoubleTerm b c (gradeEmbed u) (gradeEmbed v)
      (wickLossIndex_pair x).1 (wickLossIndex_pair x).2) := by
  rw [wickCommutator_double b v u he,wickDoubleTerm_loss_sum,wickDoubleTerm_loss_sum]

end
end YangEvenCuts
