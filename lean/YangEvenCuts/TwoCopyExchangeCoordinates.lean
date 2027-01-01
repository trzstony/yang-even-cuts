import YangEvenCuts.TwoCopyExchangeGeneral
import YangEvenCuts.TwoCopyRemovalCoordinates

namespace YangEvenCuts
open scoped BigOperators Matrix Kronecker
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

theorem cre_coordMatrix (i:ι) (S T:Finset ι) :
    coordMatrix (Reused.cre i) S T =
      if i∈S ∧ T=S.erase i then Reused.sg i (S.erase i) else 0 := by
  have h := congrArg (fun v:Reused.Fk ι=>v S)
    (coordMatrix_apply (Reused.cre i) (EuclideanSpace.single T 1))
  change ((coordMatrix (Reused.cre i))*ᵥ (WithLp.ofLp (EuclideanSpace.single T 1))) S = _ at h
  rw [Reused.cre_apply] at h
  simp only [EuclideanSpace.single,PiLp.single_apply] at h
  by_cases hi:i∈S <;> by_cases hT:T=S.erase i <;> simp [hi,hT,eq_comm] at h ⊢ <;> exact h

theorem copyTransfer_apply (i:ι) (x:CopyFock ι) (S T:Finset ι) :
    copyTransfer i x (S,T)= if i∉S ∧ i∈T then
      Reused.sg i S * Reused.sg i (T.erase i) * x (insert i S,T.erase i) else 0 := by
  unfold copyTransfer tensorOp
  change ((coordMatrix (Reused.ann i) ⊗ₖ coordMatrix (Reused.cre i))*ᵥ WithLp.ofLp x) (S,T)=_
  simp only [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,ann_coordMatrix,cre_coordMatrix]
  by_cases hs:i∈S <;> by_cases ht:i∈T
  · simp [hs,ht]
  · simp [hs,ht]
  · simp only [hs,ht,not_false_eq_true,true_and,and_self,if_true]
    rw [Finset.sum_eq_single (insert i S,T.erase i)]
    · simp
    · intro p hp hne
      by_cases hS:p.1=insert i S
      · have hT:p.2≠T.erase i := fun hT=>hne (Prod.ext hS hT)
        simp [hT]
      · simp [hS]
    · simp
  · simp [hs,ht]

theorem copyTransfer_star_apply (i:ι) (x:CopyFock ι) (S T:Finset ι) :
    star (copyTransfer i) x (S,T)= if i∈S ∧ i∉T then
      Reused.sg i (S.erase i) * Reused.sg i T * x (S.erase i,insert i T) else 0 := by
  rw [copyTransfer_star]
  unfold tensorOp
  change ((coordMatrix (Reused.cre i) ⊗ₖ coordMatrix (Reused.ann i))*ᵥ WithLp.ofLp x) (S,T)=_
  simp only [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply,ann_coordMatrix,cre_coordMatrix]
  by_cases hs:i∈S <;> by_cases ht:i∈T
  · simp [hs,ht]
  · simp only [hs,ht,not_false_eq_true,true_and,and_self,if_true]
    rw [Finset.sum_eq_single (S.erase i,insert i T)]
    · simp
    · intro p hp hne
      by_cases hS:p.1=S.erase i
      · have hT:p.2≠insert i T := fun hT=>hne (Prod.ext hS hT)
        simp [hT]
      · simp [hS]
    · simp
  · simp [hs,ht]
  · simp [hs,ht]

theorem copyTransfer_vac (i:ι) (x:CopyFock ι) (S T:Finset ι) :
    (copyTransfer i*star (copyTransfer i)) x (S,T)=
      if i∉S ∧ i∈T then x (S,T) else 0 := by
  rw [mul_apply_eq_comp,copyTransfer_apply,copyTransfer_star_apply]
  by_cases hs:i∈S <;> by_cases ht:i∈T <;>
    simp [hs,ht,Finset.erase_insert,Finset.insert_erase,← mul_assoc,Reused.sg_mul_self]
  calc
    _ = (Reused.sg i S*Reused.sg i S)*(Reused.sg i (T.erase i)*Reused.sg i (T.erase i))*x (S,T) := by ring
    _ = _ := by rw [Reused.sg_mul_self,Reused.sg_mul_self,one_mul,one_mul]

theorem copyTransfer_occ (i:ι) (x:CopyFock ι) (S T:Finset ι) :
    (star (copyTransfer i)*copyTransfer i) x (S,T)=
      if i∈S ∧ i∉T then x (S,T) else 0 := by
  rw [mul_apply_eq_comp,copyTransfer_star_apply,copyTransfer_apply]
  by_cases hs:i∈S <;> by_cases ht:i∈T <;>
    simp [hs,ht,Finset.erase_insert,Finset.insert_erase,← mul_assoc,Reused.sg_mul_self]
  calc
    _ = (Reused.sg i (S.erase i)*Reused.sg i (S.erase i))*(Reused.sg i T*Reused.sg i T)*x (S,T) := by ring
    _ = _ := by rw [Reused.sg_mul_self,Reused.sg_mul_self,one_mul,one_mul]

/-- Exact local action of the exchange rotation: vacuum and double
occupancy fixed, singly occupied states rotated with the fermionic sign. -/
theorem generalExchange_action (i:ι) (a b:ℝ) (x:CopyFock ι) (S T:Finset ι) :
    generalRotation (copyTransfer i) a b x (S,T)=
      if i∉S ∧ i∈T then (a:ℂ)*x (S,T)+
        (b:ℂ)*Reused.sg i S*Reused.sg i (T.erase i)*x (insert i S,T.erase i)
      else if i∈S ∧ i∉T then (a:ℂ)*x (S,T)-
        (b:ℂ)*Reused.sg i (S.erase i)*Reused.sg i T*x (S.erase i,insert i T)
      else x (S,T) := by
  unfold generalRotation
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,PiLp.add_apply,
    PiLp.sub_apply,PiLp.smul_apply,one_apply_eq_self,smul_eq_mul,copyTransfer_vac,
    copyTransfer_occ,copyTransfer_apply,copyTransfer_star_apply,Complex.ofReal_sub,Complex.ofReal_one]
  by_cases hs:i∈S <;> by_cases ht:i∈T <;> simp [hs,ht] <;> ring

end
end YangEvenCuts
