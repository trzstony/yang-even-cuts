import YangEvenCuts.WickCovDerivativeSkew

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickAuxDerivative (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ) : AuxOp d :=
  physicalOneBody M+physicalSkewLower (wickDprime b M)

theorem wickFock_cre (b:ℝ) (a:WickLabel d) (x:Reused.Fk (WickLabel d)) :
    wickFock b (Reused.cre a x)=
      wickLetter d a*wickFock b x-wickD b a (wickPartner d a) • wickFock b (Reused.ann (wickPartner d a) x) := by
  rw [wickFock_letter_left]
  abel

theorem wickAuxDerivative_cre (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hs:∀ i j,wickDprime b M j i= -wickDprime b M i j)
    (a:WickLabel d) (x:Reused.Fk (WickLabel d)) :
    wickAuxDerivative b M (Reused.cre a x)=Reused.cre a (wickAuxDerivative b M x)+
      (∑ s,M s a • Reused.cre s x)+(∑ s,wickDprime b M a s • Reused.ann s x) := by
  have h₁:=congrArg (fun T:AuxOp d=>T x) (physicalOneBody_comm_cre M a)
  have h₂:=congrArg (fun T:AuxOp d=>T x) (physicalSkewLower_comm_cre (wickDprime b M) hs a)
  simp only [wickComm,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.sum_apply,LinearMap.smul_apply] at h₁ h₂
  simp only [wickAuxDerivative,LinearMap.add_apply,map_add]
  rw [show (physicalOneBody M) (Reused.cre a x)=Reused.cre a (physicalOneBody M x)+(∑ s,M s a • Reused.cre s x) by rw [←h₁]; abel,
    show (physicalSkewLower (wickDprime b M)) (Reused.cre a x)=Reused.cre a (physicalSkewLower (wickDprime b M) x)+(∑ s,wickDprime b M a s • Reused.ann s x) by rw [←h₂]; abel]
  abel

theorem wickAuxDerivative_ann (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (a:WickLabel d) (x:Reused.Fk (WickLabel d)) :
    wickAuxDerivative b M (Reused.ann a x)=Reused.ann a (wickAuxDerivative b M x)-
      (∑ s,M a s • Reused.ann s x) := by
  have h₁:=congrArg (fun T:AuxOp d=>T x) (physicalOneBody_comm_ann M a)
  have h₂:=congrArg (fun T:AuxOp d=>T x) (physicalSkewLower_comm_ann (wickDprime b M) a)
  simp only [wickComm,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.neg_apply,LinearMap.zero_apply] at h₁ h₂
  simp only [wickAuxDerivative,LinearMap.add_apply,map_add]
  have he:physicalOneBody M (Reused.ann a x)=Reused.ann a (physicalOneBody M x)-(∑ s,M a s • Reused.ann s x):=by
    rw [←neg_neg (∑ s,M a s • Reused.ann s x),←h₁]
    abel
  rw [he,sub_eq_zero.mp h₂]
  abel

theorem wickAuxDerivative_vacuum (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ) :
    wickAuxDerivative b M (fockDelta ∅)=0 := by
  simp [wickAuxDerivative,physicalOneBody,physicalSkewLower,LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp,fockDelta_ann]

theorem wickDprime_contraction (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (a:WickLabel d) (x:Reused.Fk (WickLabel d)) :
    (∑ t,wickDprime b M a t • wickFock b (Reused.ann t x))=
      (∑ s,(M s a*wickD b s (wickPartner d s)) • wickFock b (Reused.ann (wickPartner d s) x))+
      wickD b a (wickPartner d a) • (∑ t,M (wickPartner d a) t • wickFock b (Reused.ann t x)) := by
  simp only [wickDprime_two,add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  congr 1
  · exact Fintype.sum_equiv (wickPartnerEquiv d) _ _ fun t=>by
      change _=(M (wickPartner d t) a*wickD b (wickPartner d t) (wickPartner d (wickPartner d t))) •
        wickFock b (Reused.ann (wickPartner d (wickPartner d t)) x)
      rw [wickPartner_involutive]
  · apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm]

end
end YangEvenCuts
