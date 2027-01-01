import YangEvenCuts.WickDoubleCost

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickDoubleTerm (b:ℝ) (a:ℕ) (v u:Reused.Fk (WickLabel d))
    (I K:Finset (WickLabel d)) : WickOp d :=
  (wickClosedWeight 1 b a I * wickClosedWeight (-1) b (a-I.card) K) •
    (wickFock b (wickLeftResidual K (wickLeftResidual I v)) *
      wickFock b (wickRightResidual K (wickRightResidual I u)))

theorem wickForwardTerm_double (b:ℝ) {a:ℕ} (v:Form (d+d) a) (u:Reused.Fk (WickLabel d))
    (I:Finset (WickLabel d)) :
    wickForwardTerm b v u I=∑ K:Finset (WickLabel d),wickDoubleTerm b a (gradeEmbed v) u I K := by
  unfold wickForwardTerm wickDoubleTerm
  by_cases h:I.card≤a
  · obtain ⟨v',hv⟩:=wickOrderedAnn_grade I v h
    rw [hv,wickInverse_exact,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro K _
    simp [wickLeftResidual,wickRightResidual,hv,smul_smul]
  · have hz:=wickOrderedAnn_excess_zero I v (by omega)
    rw [hz,wedgeFock_zero_left,map_zero,smul_zero]
    symm
    apply Finset.sum_eq_zero
    intro K _
    simp [wickLeftResidual,hz]

theorem wickCommutator_double (b:ℝ) {a c:ℕ} (v:Form (d+d) a) (u:Form (d+d) c) (ha:Even a) :
    wickFock b (gradeEmbed v)*wickFock b (gradeEmbed u)-
    wickFock b (gradeEmbed u)*wickFock b (gradeEmbed v)=
      (∑ I∈(Finset.univ.erase (∅:Finset (WickLabel d))),∑ K:Finset (WickLabel d),
        wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K)-
      (∑ I∈(Finset.univ.erase (∅:Finset (WickLabel d))),∑ K:Finset (WickLabel d),
        wickDoubleTerm b c (gradeEmbed u) (gradeEmbed v) I K) := by
  rw [wickCommutator_nonempty b v u ha]
  simp only [wickForwardTerm_double]

theorem wickDoubleCost_eq (b:ℝ) (a l k:ℕ) (v u:Reused.Fk (WickLabel d)) :
    wickDoubleCost b a l k v u=
      ∑ I:DetIndex (d+d) l,∑ K:DetIndex (d+d) k,
      ‖wickClosedWeight 1 b a I.val*wickClosedWeight (-1) b (a-I.val.card) K.val‖*
      ‖wickLeftResidual K.val (wickLeftResidual I.val v)‖*
      ‖wickRightResidual K.val (wickRightResidual I.val u)‖ := by
  unfold wickDoubleCost wickLossCost
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K _
  rw [I.property,norm_mul]
  ring

theorem wickCommutator_cost (b:ℝ) (hb:0≤b) (hb':b≤1) {a c J h:ℕ}
    (v:Form (d+d) a) (u:Form (d+d) c) (ha:a≤2*J) (hc:c≤2*J) :
    (∑ l∈Finset.range (h+1),wickDoubleCost b a l (h-l) (gradeEmbed v) (gradeEmbed u))+
    (∑ l∈Finset.range (h+1),wickDoubleCost b c l (h-l) (gradeEmbed u) (gradeEmbed v)) ≤
      2*(8*(J:ℝ))^h*‖gradeEmbed v‖*‖gradeEmbed u‖ := by
  have hv:=wickDoubleCost_total b hb hb' v u ha hc (h:=h)
  have hu:=wickDoubleCost_total b hb hb' u v hc ha (h:=h)
  calc
    _ ≤ _ := add_le_add hv hu
    _ = _ := by ring

end
end YangEvenCuts
