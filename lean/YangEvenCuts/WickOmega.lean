import YangEvenCuts.WickSharpDerivative
import YangEvenCuts.PhysicalPairCreation

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

abbrev AuxOp (d:ℕ) := EndOp (Reused.Fk (WickLabel d))

noncomputable def wickOmegaPair (i:Fin d) : AuxOp d :=
  Reused.ann (Fin.natAdd d i)*Reused.ann (Fin.castAdd d i)

noncomputable def wickOmega (d:ℕ) : AuxOp d :=
  ∑ i,wickOmegaPair i

theorem wickOmegaPair_star (i:Fin d) : wickOmegaPair i=star (physicalPairCre i) := by
  rw [physicalPairCre,star_mul,←Reused.star_ann,←Reused.star_ann,star_star,star_star]
  rfl

theorem wickOmegaPair_sq (i:Fin d) : wickOmegaPair i*wickOmegaPair i=0 := by
  rw [wickOmegaPair_star,←star_mul,physicalPairCre_sq,star_zero]

theorem wickOmegaPair_comm (i j:Fin d) : Commute (wickOmegaPair i) (wickOmegaPair j) := by
  rw [wickOmegaPair_star,wickOmegaPair_star]
  have h:=congrArg star (physicalPairCre_comm j i).eq
  simpa only [star_mul,Commute,SemiconjBy] using h

theorem wickOmega_nilpotent : IsNilpotent (wickOmega d) := by
  unfold wickOmega
  exact Commute.isNilpotent_sum (fun i _=>⟨2,by rw [pow_two,wickOmegaPair_sq]⟩)
    (fun i j _ _=>wickOmegaPair_comm i j)

theorem auxPair_comm_ann (a c t:WickLabel d) :
    Commute (Reused.ann a*Reused.ann c) (Reused.ann t) := by
  unfold Commute SemiconjBy
  rw [mul_assoc,wickAnn_anti c t,mul_neg,←mul_assoc,wickAnn_anti a t,neg_mul,neg_neg,mul_assoc]

theorem wickOmega_ann_comm (t:WickLabel d) : Commute (wickOmega d) (Reused.ann t) := by
  unfold wickOmega
  apply Commute.sum_left
  intro i _
  exact auxPair_comm_ann _ _ _

theorem auxPair_comm_cre (a c t:WickLabel d) :
    Reused.ann a*Reused.ann c*Reused.cre t-Reused.cre t*(Reused.ann a*Reused.ann c)=
      (if c=t then Reused.ann a else 0)-(if a=t then Reused.ann c else 0) := by
  have he:Reused.ann c*Reused.cre t=(if c=t then 1 else 0 : AuxOp d)-Reused.cre t*Reused.ann c:=
    eq_sub_of_add_eq (aux_ann_cre c t)
  have hf:Reused.ann a*Reused.cre t=(if a=t then 1 else 0 : AuxOp d)-Reused.cre t*Reused.ann a:=
    eq_sub_of_add_eq (aux_ann_cre a t)
  rw [mul_assoc,he,mul_sub,←mul_assoc, hf,sub_mul]
  split_ifs <;> simp [mul_assoc] <;> abel

theorem wickOmega_cre_comm_left (t:Fin d) :
    wickOmega d*Reused.cre (Fin.castAdd d t)-Reused.cre (Fin.castAdd d t)*wickOmega d=
      Reused.ann (Fin.natAdd d t) := by
  classical
  rw [wickOmega,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  simp only [wickOmegaPair,auxPair_comm_cre]
  have hz (i:Fin d):Fin.natAdd d i≠Fin.castAdd d t:=(castAdd_ne_natAdd t i).symm
  simp only [hz,if_false,sub_zero]
  have he (i:Fin d):Fin.castAdd d i=Fin.castAdd d t↔i=t:=⟨fun h=>Fin.ext (congrArg (fun x:Fin (d+d)=>x.val) h),congrArg _⟩
  simp [he]

theorem wickOmega_cre_comm_right (t:Fin d) :
    wickOmega d*Reused.cre (Fin.natAdd d t)-Reused.cre (Fin.natAdd d t)*wickOmega d=
      -Reused.ann (Fin.castAdd d t) := by
  classical
  rw [wickOmega,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  simp only [wickOmegaPair,auxPair_comm_cre,castAdd_ne_natAdd,if_false,zero_sub,Finset.sum_neg_distrib]
  have he (i:Fin d):Fin.natAdd d i=Fin.natAdd d t↔i=t:=⟨fun h=>Fin.ext (by have hh:=congrArg Fin.val h; change d+i.val=d+t.val at hh; omega),congrArg _⟩
  simp [he]

end
end YangEvenCuts
