import YangEvenCuts.RankOneMoments

/-! Any operator commuting with the Gram operator commutes with
every real spectral multiplier, including repeated eigenvalues. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem spectralDiag_commutes_operator (A P:EndOp E) (f:ℝ→ℝ)
    (h: P*(alN A+1)=(alN A+1)*P) :
    P*spectralDiag A f=spectralDiag A f*P := by
  classical
  let b := gramBasis A
  have hb (j:Fin (Module.finrank ℂ E)) :
      (alN A+1) (b j)=((gramEigenvalues A j+1:ℝ):ℂ) • b j := by
    apply b.repr.injective
    ext i
    change (gramBasis A).repr ((alN A+1) (b j)) i=_
    rw [gramBasis_diag,map_smul,PiLp.smul_apply]
    simp only [b,OrthonormalBasis.repr_self,PiLp.single_apply,smul_eq_mul]
    split_ifs <;> simp_all
  have hf (j:Fin (Module.finrank ℂ E)) :
      spectralDiag A f (b j)=(f (gramEigenvalues A j+1):ℂ) • b j := by
    apply b.repr.injective
    ext i
    change (gramBasis A).repr (spectralDiag A f (b j)) i=_
    rw [spectralDiag_repr,map_smul,PiLp.smul_apply]
    simp only [b,OrthonormalBasis.repr_self,PiLp.single_apply,smul_eq_mul]
    split_ifs <;> simp_all
  apply b.toBasis.ext
  intro j
  change P (spectralDiag A f (b j))=spectralDiag A f (P (b j))
  rw [hf,map_smul]
  apply b.repr.injective
  ext i
  change (gramBasis A).repr ((f (gramEigenvalues A j+1):ℂ) • P (b j)) i=_
  rw [map_smul,PiLp.smul_apply,spectralDiag_repr,smul_eq_mul]
  have he : (alN A+1) (P (b j))=((gramEigenvalues A j+1:ℝ):ℂ) • P (b j) := by
    have hh := congrArg (fun M:EndOp E => M (b j)) h
    change P ((alN A+1) (b j))=(alN A+1) (P (b j)) at hh
    rw [hb,map_smul] at hh
    exact hh.symm
  have hi := congrArg (fun v:E => (gramBasis A).repr v i) he
  rw [gramBasis_diag,map_smul,PiLp.smul_apply,smul_eq_mul] at hi
  by_cases hh:gramEigenvalues A j=gramEigenvalues A i
  · rw [hh]
  · have hne : ((gramEigenvalues A i+1:ℝ):ℂ) ≠ ((gramEigenvalues A j+1:ℝ):ℂ) := by
      intro hc
      apply hh
      have hreal := Complex.ofReal_injective hc
      linarith
    have hz : (gramBasis A).repr (P (b j)) i=0 := by
      apply (mul_eq_zero.mp (show (((gramEigenvalues A i+1:ℝ):ℂ)-((gramEigenvalues A j+1:ℝ):ℂ))*
        (gramBasis A).repr (P (b j)) i=0 by rw [sub_mul,hi,sub_self])).resolve_left
      exact sub_ne_zero.mpr hne
    rw [hz,mul_zero,mul_zero]

end
end YangEvenCuts
