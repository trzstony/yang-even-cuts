import YangEvenCuts.WickExactFormula
import YangEvenCuts.StartingStateProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickForwardTerm (b:ℝ) {a:ℕ} (v:Form (d+d) a) (u:Reused.Fk (WickLabel d))
    (I:Finset (WickLabel d)) : WickOp d :=
  wickClosedWeight 1 b a I • wickFock b (wedgeFock
    (wickOrderedAnn I.sort (gradeEmbed v)) (wickOrderedAnn (I.sort.map (wickPartner d)) u))

theorem wickForwardTerm_empty (b:ℝ) {a:ℕ} (v:Form (d+d) a) (u:Reused.Fk (WickLabel d)) :
    wickForwardTerm b v u ∅=wickFock b (wedgeFock (gradeEmbed v) u) := by
  simp [wickForwardTerm,wickClosedWeight,wickDeleteWeight,wickOrderedAnn]

theorem wickForward_nonempty (b:ℝ) {a:ℕ} (v:Form (d+d) a) (u:Reused.Fk (WickLabel d)) :
    wickFock b (gradeEmbed v)*wickFock b u=
      wickFock b (wedgeFock (gradeEmbed v) u)+
      ∑ I∈(Finset.univ.erase (∅:Finset (WickLabel d))),wickForwardTerm b v u I := by
  rw [wickForward_exact]
  change (∑ I:Finset (WickLabel d),wickForwardTerm b v u I)=_
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ (∅:Finset (WickLabel d))),wickForwardTerm_empty]
  
theorem wickCommutator_nonempty (b:ℝ) {a c:ℕ} (v:Form (d+d) a) (u:Form (d+d) c) (ha:Even a) :
    wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)-
    wickFock b (gradeEmbed u)*wickFock b (gradeEmbed v)=
      ∑ I∈(Finset.univ.erase (∅:Finset (WickLabel d))),wickForwardTerm b v (gradeEmbed u) I-
      ∑ I∈(Finset.univ.erase (∅:Finset (WickLabel d))),wickForwardTerm b u (gradeEmbed v) I := by
  rw [wickForward_nonempty,wickForward_nonempty,
    wedgeFock_even_comm_all _ _ (gradeEmbed_even v ha)]
  abel

end
end YangEvenCuts
