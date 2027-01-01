import YangEvenCuts.WickExpCommutator

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickCovExp (b:ℝ) (d:ℕ) : AuxOp d :=
  IsNilpotent.exp ((-(b:ℂ)) • wickOmega d)

theorem wickCov_nilpotent (b:ℝ) : IsNilpotent ((-(b:ℂ)) • wickOmega d) := by
  obtain ⟨n,hn⟩:=wickOmega_nilpotent (d:=d)
  exact ⟨n,by rw [smul_pow,hn,smul_zero]⟩

theorem wickCov_ann_comm (b:ℝ) (t:WickLabel d) :
    Commute (wickCovExp b d) (Reused.ann t) :=
  nilpotent_exp_commute _ _ ((wickOmega_ann_comm t).smul_left _) (wickCov_nilpotent b)

theorem wickCov_cre_comm (b:ℝ) (a:WickLabel d) :
    wickCovExp b d*Reused.cre a-Reused.cre a*wickCovExp b d=
      (wickD 0 a (wickPartner d a)-wickD b a (wickPartner d a)) •
        (Reused.ann (wickPartner d a)*wickCovExp b d) := by
  refine Fin.addCases ?_ ?_ a <;> intro t
  · rw [wickPartner_left,wickD_LR,wickD_LR,if_pos rfl,if_pos rfl,Complex.ofReal_zero,zero_sub]
    unfold wickCovExp
    have h:((-(b:ℂ)) • wickOmega d)*Reused.cre (Fin.castAdd d t)-
        Reused.cre (Fin.castAdd d t)*((-(b:ℂ)) • wickOmega d)=
        (-(b:ℂ)) • Reused.ann (Fin.natAdd d t) := by
      rw [smul_mul_assoc,mul_smul_comm,←smul_sub,wickOmega_cre_comm_left]
    rw [nilpotent_exp_comm _ _ _ h ((wickOmega_ann_comm (Fin.natAdd d t)).smul_left _ |>.smul_right _) (wickCov_nilpotent b),smul_mul_assoc]
  · rw [wickPartner_right,wickD_RL,wickD_RL,if_pos rfl,if_pos rfl,Complex.ofReal_zero,sub_zero]
    have hs:(1:ℂ)-(1-b)=b:=by ring
    rw [hs]
    unfold wickCovExp
    have h:((-(b:ℂ)) • wickOmega d)*Reused.cre (Fin.natAdd d t)-
        Reused.cre (Fin.natAdd d t)*((-(b:ℂ)) • wickOmega d)=
        (b:ℂ) • Reused.ann (Fin.castAdd d t) := by
      rw [smul_mul_assoc,mul_smul_comm,←smul_sub,wickOmega_cre_comm_right,smul_neg,neg_smul,neg_neg]
    rw [nilpotent_exp_comm _ _ _ h ((wickOmega_ann_comm (Fin.castAdd d t)).smul_left _ |>.smul_right _) (wickCov_nilpotent b),smul_mul_assoc]

noncomputable def wickCovMap (b:ℝ) : Reused.Fk (WickLabel d)→ₗ[ℂ] WickOp d :=
  (wickFock 0).comp (wickCovExp b d)

theorem wickCovMap_apply (b:ℝ) (x:Reused.Fk (WickLabel d)) :
    wickCovMap b x=wickFock 0 (wickCovExp b d x):=rfl

theorem wickCovMap_cre (b:ℝ) (a:WickLabel d) (x:Reused.Fk (WickLabel d)) :
    wickCovMap b (Reused.cre a x)=wickLetter d a*wickCovMap b x-
      wickD b a (wickPartner d a) • wickCovMap b (Reused.ann (wickPartner d a) x) := by
  have hh:=congrArg (fun T:AuxOp d=>T x) (wickCov_cre_comm b a)
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply] at hh
  have hcomm:=congrArg (fun T:AuxOp d=>T x) (wickCov_ann_comm b (wickPartner d a)).eq
  simp only [mul_apply_eq_comp] at hcomm
  have h₁:wickCovExp b d (Reused.cre a x)=Reused.cre a (wickCovExp b d x)+
      (wickD 0 a (wickPartner d a)-wickD b a (wickPartner d a)) • Reused.ann (wickPartner d a) (wickCovExp b d x) := by
    rw [←hh]; abel
  rw [wickCovMap_apply,wickCovMap_apply,wickCovMap_apply,hcomm,h₁,map_add,map_smul,sub_smul]
  have he:=wickFock_letter_left 0 a (wickCovExp b d x)
  rw [he]
  abel

end
end YangEvenCuts
