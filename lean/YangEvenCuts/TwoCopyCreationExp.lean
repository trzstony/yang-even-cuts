import YangEvenCuts.TwoCopyFiniteExp

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

theorem copyCre_scaled_comm (w:ι→ℝ) (i j:ι) :
    Commute ((w i:ℂ) • copyCre i) ((w j:ℂ) • copyCre j) := by
  unfold Commute SemiconjBy
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [(copyCre_comm i j).eq,mul_comm (w i:ℂ) (w j:ℂ)]

theorem copyCre_scaled_sq (w:ι→ℝ) (i:ι) :
    ((w i:ℂ) • copyCre i)*((w i:ℂ) • copyCre i)=0 := by
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,copyCre_sq,smul_zero]

theorem copyCreation_nilpotent (w:ι→ℝ) : IsNilpotent (copyCreation w) := by
  rw [copyCreation_sum]
  exact Commute.isNilpotent_sum (fun i _ => ⟨2,by rw [pow_two,copyCre_scaled_sq]⟩)
    (fun i j _ _ => copyCre_scaled_comm w i j)

theorem copyCreation_exp (w:ι→ℝ) :
    IsNilpotent.exp (copyCreation w) =
      Finset.univ.noncommProd (fun i=>1+(w i:ℂ) • copyCre i) (by
        intro i hi j hj hij
        exact (Commute.one_right (1+(w i:ℂ) • copyCre i)).add_right
          ((Commute.one_left ((w j:ℂ) • copyCre j)).add_left (copyCre_scaled_comm w i j))) := by
  rw [copyCreation_sum]
  exact exp_sum_sqzero Finset.univ (fun i=>(w i:ℂ) • copyCre i) (copyCre_scaled_comm w) (copyCre_scaled_sq w)

end
end YangEvenCuts
