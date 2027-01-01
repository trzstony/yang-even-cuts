import YangEvenCuts.WickOmega
import YangEvenCuts.WickOddFirst

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickComm (B X:WickOp d):WickOp d:=B*X-X*B

theorem wickComm_add (B X Y:WickOp d) : wickComm B (X+Y)=wickComm B X+wickComm B Y:=by
  unfold wickComm
  rw [mul_add,add_mul]
  abel

theorem wickComm_smul (B X:WickOp d) (c:ℂ) : wickComm B (c • X)=c • wickComm B X:=by
  simp [wickComm,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem wickComm_mul (B X Y:WickOp d) : wickComm B (X*Y)=wickComm B X*Y+X*wickComm B Y:=by
  unfold wickComm
  rw [sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
  abel

theorem wickD_symmetric_delta (b:ℝ) (a t:WickLabel d) :
    wickD b a t+wickD b t a=if t=wickPartner d a then 1 else 0 := by
  by_cases h:t=wickPartner d a
  · subst t
    rw [if_pos rfl,wickD_partner_sum]
  · rw [if_neg h,wickD_partner_support b a t h,wickD_partner_support b t a (by
      intro he
      apply h
      have hh:=congrArg (wickPartner d) he
      rw [wickPartner_involutive] at hh
      exact hh.symm),zero_add]

theorem wickLetter_car_delta (a t:WickLabel d) :
    wickLetter d a*wickLetter d t+wickLetter d t*wickLetter d a=
      if t=wickPartner d a then 1 else 0 := by
  rw [wickLetter_car 0,wickD_symmetric_delta]
  split_ifs <;> simp

theorem wickPairComm_letter (a c t:WickLabel d) :
    wickComm (wickLetter d a*wickLetter d c) (wickLetter d t)=
      (if t=wickPartner d c then wickLetter d a else 0)-
      (if t=wickPartner d a then wickLetter d c else 0) := by
  have he:wickLetter d c*wickLetter d t=(if t=wickPartner d c then 1 else 0 : WickOp d)-wickLetter d t*wickLetter d c:=
    eq_sub_of_add_eq (wickLetter_car_delta c t)
  have hf:wickLetter d a*wickLetter d t=(if t=wickPartner d a then 1 else 0 : WickOp d)-wickLetter d t*wickLetter d a:=
    eq_sub_of_add_eq (wickLetter_car_delta a t)
  rw [wickComm,mul_assoc,he,mul_sub,←mul_assoc,hf,sub_mul]
  split_ifs <;> simp [mul_assoc] <;> abel

noncomputable def wickLetterLinear (v:WickLabel d→ℂ) : WickOp d :=∑ t,v t • wickLetter d t

noncomputable def physicalOneBody (H:Matrix (Fin d) (Fin d) ℂ) : WickOp d :=
  ∑ i:Fin d,∑ j:Fin d,H i j • (Reused.cre i*Reused.ann j)

theorem wickComm_sum_left {ι:Type*} (s:Finset ι) (f:ι→WickOp d) (X:WickOp d):
    wickComm (∑ i∈s,f i) X=∑ i∈s,wickComm (f i) X:=by
  simp only [wickComm,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem wickComm_smul_left (B X:WickOp d) (c:ℂ) : wickComm (c • B) X=c • wickComm B X:=by
  simp [wickComm,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem physicalOneBody_comm_cre (H:Matrix (Fin d) (Fin d) ℂ) (t:Fin d) :
    wickComm (physicalOneBody H) (Reused.cre t)=∑ i:Fin d,H i t • Reused.cre i := by
  classical
  rw [physicalOneBody,wickComm_sum_left]
  simp only [wickComm_sum_left,wickComm_smul_left]
  apply Finset.sum_congr rfl
  intro i _
  have hh (j:Fin d):wickComm (Reused.cre i*Reused.ann j) (Reused.cre t)=
      if t=j then Reused.cre i else 0:=by
    rw [←wickLetter_left i,←wickLetter_right j,←wickLetter_left t,wickPairComm_letter,
      wickPartner_right,wickPartner_left]
    have h:Fin.castAdd d t≠Fin.natAdd d i:=castAdd_ne_natAdd t i
    have he:Fin.castAdd d t=Fin.castAdd d j↔t=j:=⟨fun e=>Fin.ext (congrArg (fun x:Fin (d+d)=>x.val) e),congrArg _⟩
    rw [if_neg h,sub_zero]
    simp only [he,wickLetter_left]
  simp only [hh,smul_ite,smul_zero]
  simp

theorem physicalOneBody_comm_ann (H:Matrix (Fin d) (Fin d) ℂ) (t:Fin d) :
    wickComm (physicalOneBody H) (Reused.ann t)= -(∑ j:Fin d,H t j • Reused.ann j) := by
  classical
  rw [physicalOneBody,wickComm_sum_left]
  simp only [wickComm_sum_left,wickComm_smul_left]
  rw [Finset.sum_comm]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hh (i:Fin d):wickComm (Reused.cre i*Reused.ann j) (Reused.ann t)=
      -(if t=i then Reused.ann j else 0):=by
    rw [←wickLetter_left i,←wickLetter_right j,←wickLetter_right t,wickPairComm_letter,
      wickPartner_right,wickPartner_left,wickLetter_left,wickLetter_right]
    have h:Fin.natAdd d t≠Fin.castAdd d j:=(castAdd_ne_natAdd j t).symm
    have he:Fin.natAdd d t=Fin.natAdd d i↔t=i:=⟨fun e=>Fin.ext (by have hh:=congrArg (fun x:Fin (d+d)=>x.val) e; change d+t.val=d+i.val at hh; omega),congrArg _⟩
    rw [if_neg h,zero_sub]
    simp only [he]
  simp only [hh,smul_neg,Finset.sum_neg_distrib,smul_ite,smul_zero]
  simp

end
end YangEvenCuts
