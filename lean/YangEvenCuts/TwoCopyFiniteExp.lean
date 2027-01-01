import YangEvenCuts.TwoCopyCAR
import YangEvenCuts.NilpotentProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

theorem copyAnn_scaled_comm (w:ι→ℝ) (i j:ι) :
    Commute ((w i:ℂ) • copyAnn i) ((w j:ℂ) • copyAnn j) := by
  unfold Commute SemiconjBy
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [(copyAnn_comm i j).eq,mul_comm (w i:ℂ) (w j:ℂ)]

theorem copyAnn_scaled_sq (w:ι→ℝ) (i:ι) :
    ((w i:ℂ) • copyAnn i)*((w i:ℂ) • copyAnn i)=0 := by
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,copyAnn_sq,smul_zero]

theorem copyContraction_nilpotent (w:ι→ℝ) : IsNilpotent (copyContraction w) := by
  unfold copyContraction
  exact Commute.isNilpotent_sum (fun i _ => ⟨2,by rw [pow_two,copyAnn_scaled_sq]⟩)
    (fun i j _ _ => copyAnn_scaled_comm w i j)

theorem copyContraction_exp (w:ι→ℝ) :
    IsNilpotent.exp (copyContraction w) =
      Finset.univ.noncommProd (fun i=>1+(w i:ℂ) • copyAnn i) (by
        intro i hi j hj hij
        exact (Commute.one_right (1+(w i:ℂ) • copyAnn i)).add_right ((Commute.one_left ((w j:ℂ) • copyAnn j)).add_left (copyAnn_scaled_comm w i j))) := by
  exact exp_sum_sqzero Finset.univ (fun i=>(w i:ℂ) • copyAnn i) (copyAnn_scaled_comm w) (copyAnn_scaled_sq w)

end
end YangEvenCuts
