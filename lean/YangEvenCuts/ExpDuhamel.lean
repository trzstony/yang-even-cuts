import YangEvenCuts.ExponentialSandwich

/-! Exact Duhamel identity for the finite Gram spectral exponential,
and a norm estimate for each off-diagonal exponential commutator. -/
namespace YangEvenCuts
open scoped BigOperators Interval
open MeasureTheory Set
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem expGram_sum_complex (A:EndOp E) (u:ℝ) (x:E) :
    expGram A u x=∑ i, ((Real.exp (u*spectralRate A i):ℂ)*((gramBasis A).repr x i)) • gramBasis A i := by
  rw [← (gramBasis A).sum_repr (expGram A u x)]
  apply Finset.sum_congr rfl; intro i _
  rw [expGram,spectralDiag_repr]
  rfl

theorem expGram_sandwich (A X:EndOp E) (x:E) (u v:ℝ) :
    expGram A (u-v) (X (expGram A v x)) =
      sandwich (spectralRate A) (sandwichCoeff A X x) u v := by
  unfold sandwich
  rw [expGram_sum_complex A v x]
  simp only [map_sum,map_smul,Finset.smul_sum]
  -- Expand each remaining spectral exponential.
  simp only [expGram_sum_complex,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold sandwichCoeff
  -- Explicit scalar action on the same basis vector.
  simp only [Real.exp_add,Complex.ofReal_mul, RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
  congr 1
  let r := Real.exp (v*spectralRate A j)
  let s := Real.exp ((u-v)*spectralRate A i)
  let a := (gramBasis A).repr x j
  let b := (gramBasis A).repr (X (gramBasis A j)) i
  change (r:ℂ)*a*((s:ℂ)*b) = ((s*r:ℝ):ℂ)*(a*b)
  rw [Complex.ofReal_mul]
  ring

theorem gramD_basis (A:EndOp E) (i:Fin (Module.finrank ℂ E)) :
    gramD A (gramBasis A i)=(spectralRate A i:ℂ) • gramBasis A i := by
  classical
  apply (gramBasis A).repr.injective
  ext j
  rw [gramD,spectralDiag_repr,map_smul,PiLp.smul_apply,smul_eq_mul,(gramBasis A).repr_self]
  by_cases he : i=j
  · subst j; simp [spectralRate]
  · simp [PiLp.single_apply,he,Ne.symm he]

set_option maxHeartbeats 600000 in
theorem sandwichResidual_eq (A X:EndOp E) (x:E) (u v:ℝ) :
    sandwichResidual (spectralRate A) (sandwichCoeff A X x) u v =
      sandwich (spectralRate A) (sandwichCoeff A (opComm X (gramD A)) x) u v := by
  unfold sandwichResidual sandwich
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold sandwichCoeff
  have he : (gramBasis A).repr ((opComm X (gramD A)) (gramBasis A j)) i =
      ((spectralRate A j:ℂ)-(spectralRate A i:ℂ)) * (gramBasis A).repr (X (gramBasis A j)) i := by
    rw [opComm,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,gramD_basis,map_smul,
      map_sub,PiLp.sub_apply,map_smul,PiLp.smul_apply,smul_eq_mul,gramD,spectralDiag_repr]
    simp only [spectralRate]
    ring
  rw [he]
  simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),Complex.ofReal_mul,Complex.ofReal_sub,smul_smul]
  congr 1
  let r := Real.exp ((u-v)*spectralRate A i+v*spectralRate A j)
  let p := spectralRate A j
  let q := spectralRate A i
  let a := (gramBasis A).repr x j
  let b := (gramBasis A).repr (X (gramBasis A j)) i
  change (((p-q)*r:ℝ):ℂ)*(a*b) = (r:ℂ)*(a*(((p:ℂ)-(q:ℂ))*b))
  rw [Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem expGram_comm_integral (A X:EndOp E) (x:E) (u:ℝ) :
    (∫ v in 0..u, expGram A (u-v) ((opComm (gramD A) X) (expGram A v x))) =
      (opComm (expGram A u) X) x := by
  haveI := FiniteDimensional.completeSpace ℂ E
  have h := sandwich_integral (spectralRate A) (sandwichCoeff A X x) u
  simp_rw [sandwichResidual_eq,← expGram_sandwich] at h
  simp only [sub_self,expGram_zero,one_apply_eq_self,sub_zero] at h
  have hd : ∀ v:ℝ, expGram A (u-v) ((opComm X (gramD A)) (expGram A v x)) =
      -(expGram A (u-v) ((opComm (gramD A) X) (expGram A v x))) := by
    intro v
    rw [opComm_antisymm X (gramD A),LinearMap.neg_apply,map_neg]
  simp_rw [hd] at h
  rw [intervalIntegral.integral_neg] at h
  simp only [opComm,LinearMap.sub_apply,mul_apply_eq_comp] at h ⊢
  exact neg_eq_iff_eq_neg.mp h |>.trans (by abel)

theorem expGram_comm_integrand_continuous (A X:EndOp E) (x:E) (u:ℝ) :
    Continuous (fun v:ℝ => expGram A (u-v) ((opComm (gramD A) X) (expGram A v x))) := by
  haveI := FiniteDimensional.completeSpace ℂ E
  have h : Continuous (fun v:ℝ => sandwichResidual (spectralRate A) (sandwichCoeff A X x) u v) :=
    sandwichResidual_continuous (spectralRate A) (sandwichCoeff A X x) u
  have hh : (fun v:ℝ => sandwichResidual (spectralRate A) (sandwichCoeff A X x) u v) =
      fun v => expGram A (u-v) ((opComm X (gramD A)) (expGram A v x)) := by
    funext v
    rw [sandwichResidual_eq,← expGram_sandwich]
  rw [hh] at h
  have he : ∀ v:ℝ, expGram A (u-v) ((opComm X (gramD A)) (expGram A v x)) =
      -(expGram A (u-v) ((opComm (gramD A) X) (expGram A v x))) := by
    intro v
    rw [opComm_antisymm X (gramD A),LinearMap.neg_apply,map_neg]
  simp_rw [he] at h
  simpa using h.neg

#print axioms expGram_comm_integral
end
end YangEvenCuts
