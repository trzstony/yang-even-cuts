import YangEvenCuts.WickLossSum
import YangEvenCuts.WickOddCost

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

/-- Exact double-contraction reindexing for the odd higher-loss terms. -/
theorem wickDoubleTerm_high_sum (b:ℝ) {a:ℕ} (v u:Form (d+d) a) :
    (∑ I∈(Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)),∑ K:Finset (WickLabel d),
      wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K)=
    ∑ x:WickLossIndex d a a,if 2≤(wickLossIndex_pair x).1.card then
      wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) (wickLossIndex_pair x).1 (wickLossIndex_pair x).2 else 0 := by
  classical
  rw [←wickLossIndex_sum (fun I K=>if 2≤I.card then wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K else 0)]
  let S:Finset (Finset (WickLabel d)×Finset (WickLabel d)):=
    (Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card)).product Finset.univ
  let F:=fun p:Finset (WickLabel d)×Finset (WickLabel d)=>wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) p.1 p.2
  have hs:(∑ p∈S,F p)=∑ I∈Finset.univ.filter (fun I:Finset (WickLabel d)=>2≤I.card),∑ K:Finset (WickLabel d),F (I,K):=Finset.sum_product _ _ _
  change _=∑ p∈wickLossPairs d a a,if 2≤p.1.card then F p else 0
  rw [←hs,←Finset.sum_filter]
  have he:(wickLossPairs d a a).filter (fun p=>2≤p.1.card)=S.filter (fun p=>p.1.card+p.2.card≤a):=by
    ext p
    simp [wickLossPairs,S]
    constructor
    · rintro ⟨⟨_,h⟩,hh⟩
      exact ⟨hh,h⟩
    · rintro ⟨hh,h⟩
      exact ⟨⟨Finset.card_pos.mp (by omega),h⟩,hh⟩
  rw [he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp:p.1.card+p.2.card≤a
  · simp [hp]
  · rw [if_neg hp]
    exact wickDoubleTerm_excess b v u p.1 p.2 (by omega)

end
end YangEvenCuts
