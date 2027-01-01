import YangEvenCuts.WickOddCost

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}
attribute [local irreducible] wickFock gradeEmbed

noncomputable def wickEulerWeight (b:ℝ) (t:WickLabel d) : ℝ :=
  Fin.addCases (fun _ : Fin d=>1-b) (fun _ : Fin d=>b) t

theorem wickEulerWeight_left (b:ℝ) (i:Fin d) : wickEulerWeight b (Fin.castAdd d i)=1-b:=Fin.addCases_left i
theorem wickEulerWeight_right (b:ℝ) (i:Fin d) : wickEulerWeight b (Fin.natAdd d i)=b:=Fin.addCases_right i

theorem wickEulerWeight_partner (b:ℝ) (t:WickLabel d) :
    wickEulerWeight b (wickPartner d t)=1-wickEulerWeight b t := by
  refine Fin.addCases ?_ ?_ t <;> intro i
  · rw [wickPartner_left,wickEulerWeight_left,wickEulerWeight_right]; ring
  · rw [wickPartner_right,wickEulerWeight_left,wickEulerWeight_right]

theorem wickEulerWeight_bounds {b:ℝ} (hb:0≤b) (hb':b≤1) (t:WickLabel d) :
    0≤wickEulerWeight b t ∧ wickEulerWeight b t≤1 := by
  refine Fin.addCases ?_ ?_ t <;> intro i
  · rw [wickEulerWeight_left]; constructor <;> linarith
  · rw [wickEulerWeight_right]; exact ⟨hb,hb'⟩

noncomputable def wickEulerSum (b:ℝ) (v:Reused.Fk (WickLabel d)) : Reused.Fk (WickLabel d) :=
  ∑ t:WickLabel d,((wickEulerWeight b t:ℝ):ℂ) • Reused.cre t (Reused.ann t v)

noncomputable def wickEulerR (b:ℝ) (t:WickLabel d) : WickOp d :=
  ((wickEulerWeight b t:ℝ):ℂ) • wickLetter d t

theorem wickEuler_cov (b:ℝ) (t:WickLabel d) :
    ((wickEulerWeight b t:ℝ):ℂ)*wickD b t (wickPartner d t)=((b*(1-b):ℝ):ℂ) := by
  refine Fin.addCases ?_ ?_ t <;> intro i
  · rw [wickEulerWeight_left,wickPartner_left,wickD_LR,if_pos rfl]; push_cast; ring
  · rw [wickEulerWeight_right,wickPartner_right,wickD_RL,if_pos rfl]; push_cast; ring

theorem wickEuler_ann_cancel (v:Reused.Fk (WickLabel d)) :
    (∑ t:WickLabel d,Reused.ann (wickPartner d t) (Reused.ann t v))=0 := by
  rw [Fin.sum_univ_add]
  simp only [wickPartner_left,wickPartner_right,←mul_apply_eq_comp]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [wickAnn_anti (Fin.natAdd d i) (Fin.castAdd d i),LinearMap.neg_apply,neg_add_cancel]

theorem wickEuler_identity (b:ℝ) (v:Reused.Fk (WickLabel d)) :
    wickFock b (wickEulerSum b v)=
      ∑ t:WickLabel d,wickEulerR b t*wickFock b (Reused.ann t v) := by
  unfold wickEulerSum wickEulerR
  simp only [map_sum,map_smul,smul_mul_assoc,wickFock_letter_left,smul_add,smul_smul,wickEuler_cov,Finset.sum_add_distrib,←Finset.smul_sum,←map_sum,wickEuler_ann_cancel,map_zero,smul_zero,add_zero]
  rw [map_sum]; simp only [map_smul]

end
end YangEvenCuts
