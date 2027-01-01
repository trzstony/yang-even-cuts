import YangEvenCuts.TwoCopyTensor
import YangEvenCuts.GenericPairCAR

/-! Pair removals on the ordinary tensor square commute across orbitals,
because the two fermionic anticommutation signs cancel. -/
namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
abbrev CopyFock (ι:Type*) [Fintype ι] := EuclideanSpace ℂ (Finset ι × Finset ι)
abbrev CopyOp (ι:Type*) [Fintype ι] := CopyFock ι →ₗ[ℂ] CopyFock ι

noncomputable def copyAnn (i:ι) : CopyOp ι := tensorOp (Reused.ann i) (Reused.ann i)
noncomputable def copyCre (i:ι) : CopyOp ι := star (copyAnn i)

theorem copyCre_eq (i:ι) : copyCre i=tensorOp (star (Reused.ann i)) (star (Reused.ann i)) := by
  exact tensorOp_star _ _

theorem tensorOp_neg_neg {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A:EuclideanSpace ℂ ι→ₗ[ℂ] EuclideanSpace ℂ ι)
    (B:EuclideanSpace ℂ κ→ₗ[ℂ] EuclideanSpace ℂ κ) :
    tensorOp (-A) (-B)=tensorOp A B := by
  rw [← neg_one_smul ℂ A,← neg_one_smul ℂ B,tensorOp_smul_left,tensorOp_smul_right,smul_smul]
  norm_num

theorem copyAnn_sq (i:ι) : copyAnn i*copyAnn i=0 := by
  unfold copyAnn
  rw [← tensorOp_mul,car_sq_zero (E:=Reused.Fk ι) Reused.ann Reused.car_ann,tensorOp_zero_left]

theorem copyCre_sq (i:ι) : copyCre i*copyCre i=0 := by
  unfold copyCre
  have h := congrArg star (copyAnn_sq i)
  simpa only [star_mul,star_zero] using h

theorem copyAnn_comm (i j:ι) : Commute (copyAnn i) (copyAnn j) := by
  unfold Commute SemiconjBy copyAnn
  rw [← tensorOp_mul,← tensorOp_mul]
  rw [car_anti_neg Reused.ann Reused.car_ann i j,tensorOp_neg_neg]

theorem copyAnn_cre_comm (i j:ι) (hne:i≠j) : Commute (copyAnn i) (copyCre j) := by
  unfold Commute SemiconjBy
  rw [copyCre_eq]
  unfold copyAnn
  rw [← tensorOp_mul,← tensorOp_mul]
  rw [car_mixed_neg Reused.ann Reused.car_ann i j hne,tensorOp_neg_neg]

theorem copyCre_ann_comm (i j:ι) (hne:i≠j) : Commute (copyCre i) (copyAnn j) :=
  (copyAnn_cre_comm j i hne.symm).symm

theorem copyCre_comm (i j:ι) : Commute (copyCre i) (copyCre j) := by
  unfold copyCre
  unfold Commute SemiconjBy
  have h := congrArg star (copyAnn_comm j i).eq
  simpa only [star_mul] using h

theorem copyAnn_triple (i:ι) : copyAnn i*copyCre i*copyAnn i=copyAnn i := by
  rw [copyCre_eq]
  unfold copyAnn
  rw [← tensorOp_mul,← tensorOp_mul,car_diag_triple (E:=Reused.Fk ι) Reused.ann Reused.car_ann]

theorem copyCre_triple (i:ι) : copyCre i*copyAnn i*copyCre i=copyCre i := by
  have h := congrArg star (copyAnn_triple i)
  unfold copyCre at *
  simpa only [star_mul,star_star,mul_assoc] using h

noncomputable def copyContraction (w:ι→ℝ) : CopyOp ι :=
  ∑ i, (w i:ℂ) • copyAnn i

noncomputable def copyCreation (w:ι→ℝ) : CopyOp ι := star (copyContraction w)

theorem copyCreation_sum (w:ι→ℝ) : copyCreation w=∑ i,(w i:ℂ) • copyCre i := by
  unfold copyCreation copyContraction copyCre
  simp only [star_sum,star_smul,Complex.star_def,Complex.conj_ofReal]

theorem copyContraction_comm (w v:ι→ℝ) : Commute (copyContraction w) (copyContraction v) := by
  unfold Commute SemiconjBy copyContraction
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (f:=fun j i => ((v j:ℂ)*(w i:ℂ)) • (copyAnn i*copyAnn j))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(copyAnn_comm i j).eq,mul_comm (v j:ℂ) (w i:ℂ)]

end
end YangEvenCuts
