import YangEvenCuts.TwoCopyLocalCommute
import YangEvenCuts.TwoCopyOccupation

namespace YangEvenCuts
open scoped BigOperators Matrix Kronecker
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

/-- A transfer from the first copy to the second, including the two
intra-copy fermionic signs. This exchanges single occupancies. -/
noncomputable def copyTransfer (i:ι) : CopyOp ι :=
  tensorOp (Reused.ann i) (Reused.cre i)

theorem copyTransfer_star (i:ι) :
    star (copyTransfer i)=tensorOp (Reused.cre i) (Reused.ann i) := by
  unfold copyTransfer
  rw [tensorOp_star,Reused.star_ann,← Reused.star_ann,star_star]

theorem copyTransfer_sq (i:ι) : copyTransfer i*copyTransfer i=0 := by
  unfold copyTransfer
  rw [← tensorOp_mul,car_sq_zero (E:=Reused.Fk ι) Reused.ann Reused.car_ann,tensorOp_zero_left]

theorem copyTransfer_triple (i:ι) :
    copyTransfer i*star (copyTransfer i)*copyTransfer i=copyTransfer i := by
  rw [copyTransfer_star]
  unfold copyTransfer
  rw [← tensorOp_mul,← tensorOp_mul]
  have h := car_diag_triple (E:=Reused.Fk ι) Reused.ann Reused.car_ann i
  rw [← Reused.star_ann,h]
  have h' := congrArg star h
  simp only [star_mul,star_star] at h'
  rw [mul_assoc,h']

theorem copyTransfer_comm (i j:ι) (h:i≠j) :
    Commute (copyTransfer i) (copyTransfer j) := by
  unfold Commute SemiconjBy copyTransfer
  rw [← tensorOp_mul,← tensorOp_mul]
  have hc : Reused.cre i * Reused.cre j = -(Reused.cre j * Reused.cre i) := by
    have e := congrArg star (car_anti_neg Reused.ann Reused.car_ann j i)
    simpa only [star_mul,star_neg,Reused.star_ann] using e
  rw [car_anti_neg Reused.ann Reused.car_ann i j,hc,tensorOp_neg_neg]

theorem copyTransfer_mixed_comm (i j:ι) (h:i≠j) :
    Commute (copyTransfer i) (star (copyTransfer j)) := by
  unfold Commute SemiconjBy
  rw [copyTransfer_star]
  unfold copyTransfer
  rw [← tensorOp_mul,← tensorOp_mul]
  simp only [← Reused.star_ann]
  have he : star (Reused.ann i)*Reused.ann j = -(Reused.ann j*star (Reused.ann i)) := by
    have hh := car_mixed_neg Reused.ann Reused.car_ann j i h.symm
    rw [hh,neg_neg]
  rw [car_mixed_neg Reused.ann Reused.car_ann i j h,he,tensorOp_neg_neg]

/-- The exchange rotation acts on singly occupied pairs and fixes
the vacuum and double occupancies.  It is an actual isometry. -/
noncomputable def exchangeRotation (w:ι→ℝ) (s:Finset ι) : CopyOp ι :=
  s.noncommProd (fun i=>localRotation (copyTransfer i) (w i)) (by
    intro i hi j hj hij
    apply localRotation_commute
    · exact copyTransfer_comm i j hij
    · exact copyTransfer_mixed_comm i j hij
    · exact (copyTransfer_mixed_comm j i hij.symm).symm
    · unfold Commute SemiconjBy
      have h := congrArg star (copyTransfer_comm j i hij.symm).eq
      simpa only [star_mul] using h)

theorem exchangeRotation_norm (w:ι→ℝ) (s:Finset ι) (x:CopyFock ι) :
    ‖exchangeRotation w s x‖=‖x‖ := by
  apply star_mul_one_norm
  unfold exchangeRotation
  apply noncommProd_star_mul_one
  intro i hi
  exact localRotation_star_mul _ (copyTransfer_sq i) (copyTransfer_triple i) _

end
end YangEvenCuts
