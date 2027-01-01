import YangEvenCuts.MajoranaReturn

namespace YangEvenCuts
section
variable {d:ℕ}

theorem majoranaD_left_same (i:Fin (d+d)) :
    majoranaD i*majorana (d+d) (doubledLabelLeft i)= -majorana (d+d) (doubledLabelRight i) := by
  unfold majoranaD
  rw [mul_assoc,majorana_anti _ _ (doubledLabel_ne i i).symm,mul_neg,← mul_assoc,majorana_sq,one_mul]

theorem left_majoranaD_same (i:Fin (d+d)) :
    majorana (d+d) (doubledLabelLeft i)*majoranaD i=majorana (d+d) (doubledLabelRight i) := by
  unfold majoranaD
  rw [← mul_assoc,majorana_sq,one_mul]

theorem majoranaD_right_same (i:Fin (d+d)) :
    majoranaD i*majorana (d+d) (doubledLabelRight i)=majorana (d+d) (doubledLabelLeft i) := by
  unfold majoranaD
  rw [mul_assoc,majorana_sq,mul_one]

theorem right_majoranaD_same (i:Fin (d+d)) :
    majorana (d+d) (doubledLabelRight i)*majoranaD i= -majorana (d+d) (doubledLabelLeft i) := by
  unfold majoranaD
  rw [← mul_assoc,majorana_anti _ _ (doubledLabel_ne i i).symm,neg_mul,mul_assoc,majorana_sq,mul_one]

theorem majoranaD_left_distinct (i j:Fin (d+d)) (h:i≠j) :
    Commute (majoranaD i) (majorana (d+d) (doubledLabelLeft j)) := by
  let A:=majorana (d+d) (doubledLabelLeft i)
  let B:=majorana (d+d) (doubledLabelRight i)
  let C:=majorana (d+d) (doubledLabelLeft j)
  have hBC:B*C= -(C*B):=majorana_anti _ _ (doubledLabel_ne j i).symm
  have hAC:A*C= -(C*A):=majorana_anti _ _ (fun e=>h (doubledLabelLeft_injective e))
  change A*B*C=C*(A*B)
  rw [mul_assoc,hBC,mul_neg,← mul_assoc,hAC,neg_mul,neg_neg,mul_assoc]

theorem majoranaD_right_distinct (i j:Fin (d+d)) (h:i≠j) :
    Commute (majoranaD i) (majorana (d+d) (doubledLabelRight j)) := by
  let A:=majorana (d+d) (doubledLabelLeft i)
  let B:=majorana (d+d) (doubledLabelRight i)
  let C:=majorana (d+d) (doubledLabelRight j)
  have hBC:B*C= -(C*B):=majorana_anti _ _ (fun e=>h (doubledLabelRight_injective e))
  have hAC:A*C= -(C*A):=majorana_anti _ _ (doubledLabel_ne i j)
  change A*B*C=C*(A*B)
  rw [mul_assoc,hBC,mul_neg,← mul_assoc,hAC,neg_mul,neg_neg,mul_assoc]

end
end YangEvenCuts
