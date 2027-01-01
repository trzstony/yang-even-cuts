import YangEvenCuts.WickResidualNormalize

namespace YangEvenCuts
section
variable {d:ℕ}

noncomputable def wickDoubleLeftCoeff {a:ℕ} (v:Form (d+d) a) (I K:Finset (WickLabel d)) :
    Form (d+d) (a-(I.card+K.card)) :=
  fun A=>wickLeftResidual K (wickLeftResidual I (gradeEmbed v)) A.val

noncomputable def wickDoubleRightCoeff {a:ℕ} (v:Form (d+d) a) (I K:Finset (WickLabel d)) :
    Form (d+d) (a-(I.card+K.card)) :=
  fun A=>wickRightResidual K (wickRightResidual I (gradeEmbed v)) A.val

theorem wickDoubleLeft_grade {a:ℕ} (v:Form (d+d) a) (I K:Finset (WickLabel d))
    (h:I.card+K.card≤a) :
    gradeEmbed (wickDoubleLeftCoeff v I K)=wickLeftResidual K (wickLeftResidual I (gradeEmbed v)) := by
  obtain ⟨u,hu⟩:=wickOrderedAnn_grade I v (by omega)
  have hu':wickLeftResidual I (gradeEmbed v)=gradeEmbed u:=hu
  obtain ⟨w,hw⟩:=wickOrderedAnn_grade K u (by omega)
  have hw':wickLeftResidual K (gradeEmbed u)=gradeEmbed w:=hw
  rw [hu',hw']
  have he:wickDoubleLeftCoeff v I K=regrade (Nat.sub_sub a I.card K.card) w:=by
    ext A
    unfold wickDoubleLeftCoeff
    rw [hu',hw',gradeEmbed_at,dif_pos (by rw [Nat.sub_sub]; exact A.property)]
    rw [regrade_apply]
  rw [he,gradeEmbed_regrade]

theorem wickDoubleRight_grade {a:ℕ} (v:Form (d+d) a) (I K:Finset (WickLabel d))
    (h:I.card+K.card≤a) :
    gradeEmbed (wickDoubleRightCoeff v I K)=wickRightResidual K (wickRightResidual I (gradeEmbed v)) := by
  obtain ⟨u,hu⟩:=wickPartner_grade I v (by omega)
  have hu':wickRightResidual I (gradeEmbed v)=gradeEmbed u:=hu
  obtain ⟨w,hw⟩:=wickPartner_grade K u (by omega)
  have hw':wickRightResidual K (gradeEmbed u)=gradeEmbed w:=hw
  rw [hu',hw']
  have he:wickDoubleRightCoeff v I K=regrade (Nat.sub_sub a I.card K.card) w:=by
    ext A
    unfold wickDoubleRightCoeff
    rw [hu',hw',gradeEmbed_at,dif_pos (by rw [Nat.sub_sub]; exact A.property)]
    rw [regrade_apply]
  rw [he,gradeEmbed_regrade]

theorem wickDoubleLeft_excess {a:ℕ} (v:Form (d+d) a) (I K:Finset (WickLabel d))
    (h:a<I.card+K.card) :
    wickLeftResidual K (wickLeftResidual I (gradeEmbed v))=0 := by
  by_cases hI:I.card≤a
  · obtain ⟨u,hu⟩:=wickOrderedAnn_grade I v hI
    have hu':wickLeftResidual I (gradeEmbed v)=gradeEmbed u:=hu
    rw [hu']
    exact wickOrderedAnn_excess_zero K u (by omega)
  · have hz:wickLeftResidual I (gradeEmbed v)=0:=wickOrderedAnn_excess_zero I v (by omega)
    rw [hz]; simp [wickLeftResidual]

theorem wickDoubleRight_excess {a:ℕ} (v:Form (d+d) a) (I K:Finset (WickLabel d))
    (h:a<I.card+K.card) :
    wickRightResidual K (wickRightResidual I (gradeEmbed v))=0 := by
  by_cases hI:I.card≤a
  · obtain ⟨u,hu⟩:=wickPartner_grade I v hI
    have hu':wickRightResidual I (gradeEmbed v)=gradeEmbed u:=hu
    rw [hu']
    exact wickPartner_excess_zero K u (by omega)
  · have hz:wickRightResidual I (gradeEmbed v)=0:=wickPartner_excess_zero I v (by omega)
    rw [hz]; simp [wickRightResidual]

theorem wickDoubleTerm_excess {a c:ℕ} (b:ℝ) (v:Form (d+d) a) (u:Form (d+d) c)
    (I K:Finset (WickLabel d)) (h:min a c<I.card+K.card) :
    wickDoubleTerm b a (gradeEmbed v) (gradeEmbed u) I K=0 := by
  unfold wickDoubleTerm
  by_cases ha:a<I.card+K.card
  · rw [wickDoubleLeft_excess v I K ha,map_zero,zero_mul,smul_zero]
  · rw [wickDoubleRight_excess u I K (by omega),map_zero,mul_zero,smul_zero]

end
end YangEvenCuts
