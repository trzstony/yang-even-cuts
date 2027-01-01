import YangEvenCuts.TwoCopyCAR
import YangEvenCuts.TwoCopyDilationFactor
import YangEvenCuts.FockDiagonalWeight

namespace YangEvenCuts
open scoped BigOperators Matrix Kronecker
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
local notation "F" => Reused.Fk ι
local notation "EOp" => F→ₗ[ℂ] F

theorem copySingle_vacancy (i:ι) (x:F) (S:Finset ι) :
    (Reused.ann i (Reused.cre i x)) S=if i∈S then 0 else x S := by
  rw [Reused.ann_apply,Reused.cre_apply]
  by_cases hi:i∈S
  · simp [hi]
  · simp [hi,Finset.erase_insert hi,← mul_assoc,Reused.sg_mul_self]

theorem copySingle_occupation (i:ι) (x:F) (S:Finset ι) :
    (Reused.cre i (Reused.ann i x)) S=if i∈S then x S else 0 := by
  rw [Reused.cre_apply,Reused.ann_apply]
  by_cases hi:i∈S
  · simp [hi,Finset.insert_erase hi,← mul_assoc,Reused.sg_mul_self]
  · simp [hi]

noncomputable def vacancyDiag (i:ι) : Finset ι→ℂ := fun S => if i∈S then 0 else 1
noncomputable def occupationDiag (i:ι) : Finset ι→ℂ := fun S => if i∈S then 1 else 0

theorem ann_cre_matrix (i:ι) : coordMatrix (Reused.ann i*Reused.cre i)=Matrix.diagonal (vacancyDiag i) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  ext S
  rw [coordMatrix_apply,mul_apply_eq_comp,copySingle_vacancy]
  change (if i∈S then 0 else x S)=(Matrix.diagonal (vacancyDiag i)*ᵥ WithLp.ofLp x) S
  rw [Matrix.mulVec_diagonal]
  by_cases hi:i∈S <;> simp [vacancyDiag,hi]

theorem cre_ann_matrix (i:ι) : coordMatrix (Reused.cre i*Reused.ann i)=Matrix.diagonal (occupationDiag i) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  ext S
  rw [coordMatrix_apply,mul_apply_eq_comp,copySingle_occupation]
  change (if i∈S then x S else 0)=(Matrix.diagonal (occupationDiag i)*ᵥ WithLp.ofLp x) S
  rw [Matrix.mulVec_diagonal]
  by_cases hi:i∈S <;> simp [occupationDiag,hi]

theorem copyPair_vacancy (i:ι) (x:CopyFock ι) (S T:Finset ι) :
    (copyAnn i*copyCre i) x (S,T) = if i∉S ∧ i∉T then x (S,T) else 0 := by
  rw [copyCre_eq,Reused.star_ann]
  unfold copyAnn
  rw [← tensorOp_mul]
  unfold tensorOp
  rw [ann_cre_matrix,Matrix.diagonal_kronecker_diagonal]
  change (Matrix.diagonal (fun p:Finset ι×Finset ι => vacancyDiag i p.1*vacancyDiag i p.2)*ᵥ
    WithLp.ofLp x) (S,T)=_
  rw [Matrix.mulVec_diagonal]
  by_cases hs:i∈S <;> by_cases ht:i∈T <;> simp [vacancyDiag,hs,ht]

theorem copyPair_occupation (i:ι) (x:CopyFock ι) (S T:Finset ι) :
    (copyCre i*copyAnn i) x (S,T) = if i∈S ∧ i∈T then x (S,T) else 0 := by
  rw [copyCre_eq,Reused.star_ann]
  unfold copyAnn
  rw [← tensorOp_mul]
  unfold tensorOp
  rw [cre_ann_matrix,Matrix.diagonal_kronecker_diagonal]
  change (Matrix.diagonal (fun p:Finset ι×Finset ι => occupationDiag i p.1*occupationDiag i p.2)*ᵥ
    WithLp.ofLp x) (S,T)=_
  rw [Matrix.mulVec_diagonal]
  by_cases hs:i∈S <;> by_cases ht:i∈T <;> simp [occupationDiag,hs,ht]

theorem localDilation_action (i:ι) (g:ℝ) (x:CopyFock ι) (S T:Finset ι) :
    localDilation (copyAnn i) g x (S,T)=
      (if i∉S ∧ i∉T then (g:ℂ) else if i∈S ∧ i∈T then ((g⁻¹:ℝ):ℂ) else 1)*x (S,T) := by
  unfold localDilation
  change (1+((g-1:ℝ):ℂ) • (copyAnn i*copyCre i)+((g⁻¹-1:ℝ):ℂ) • (copyCre i*copyAnn i)) x (S,T)=_
  simp only [LinearMap.add_apply,LinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,
    one_apply_eq_self,smul_eq_mul,copyPair_vacancy,copyPair_occupation,Complex.ofReal_sub,Complex.ofReal_one]
  by_cases hs:i∈S <;> by_cases ht:i∈T <;> simp [hs,ht] <;> ring

end
end YangEvenCuts
