import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Mul

namespace YangEvenCuts
open scoped BigOperators
section
variable {R:Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

noncomputable def leftCLM (B:R) : R→L[ℂ] R:=ContinuousLinearMap.mul ℂ R B
noncomputable def rightCLM (B:R) : R→L[ℂ] R:=(ContinuousLinearMap.mul ℂ R).flip B

theorem leftCLM_apply (B X:R) : leftCLM B X=B*X:=rfl
theorem rightCLM_apply (B X:R) : rightCLM B X=X*B:=rfl

theorem leftCLM_pow_apply (B X:R) (k:ℕ) : ((leftCLM B)^k) X=B^k*X := by
  induction k with
  | zero=>simp
  | succ k ih => rw [pow_succ',ContinuousLinearMap.mul_apply,leftCLM_apply,ih,←mul_assoc,pow_succ']

theorem rightCLM_pow_apply (B X:R) (k:ℕ) : ((rightCLM B)^k) X=X*B^k := by
  induction k with
  | zero=>simp
  | succ k ih => rw [pow_succ',ContinuousLinearMap.mul_apply,rightCLM_apply,ih,mul_assoc,←pow_succ]

theorem left_right_CLM_commute (B:R) : Commute (leftCLM B) (rightCLM B) := by
  apply ContinuousLinearMap.ext
  intro X
  simp [ContinuousLinearMap.mul_apply,leftCLM_apply,rightCLM_apply,mul_assoc]

theorem clm_exp_apply (T:R→L[ℂ] R) (X:R) :
    HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • ((T^k) X)) (NormedSpace.exp T X) := by
  have h:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • T^k) (NormedSpace.exp T):=by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' T).hasSum
  have hmap:=(ContinuousLinearMap.apply ℂ R X).hasSum h
  simpa using hmap

theorem leftCLM_exp (B X:R) : NormedSpace.exp (leftCLM B) X=NormedSpace.exp B*X := by
  have h:=clm_exp_apply (leftCLM B) X
  simp only [leftCLM_pow_apply] at h
  have hb:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • B^k) (NormedSpace.exp B):=by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' B).hasSum
  exact h.unique (by simpa [smul_mul_assoc] using hb.mul_right X)

theorem rightCLM_exp (B X:R) : NormedSpace.exp (rightCLM B) X=X*NormedSpace.exp B := by
  have h:=clm_exp_apply (rightCLM B) X
  simp only [rightCLM_pow_apply] at h
  have hb:HasSum (fun k:ℕ=>(k.factorial:ℂ)⁻¹ • B^k) (NormedSpace.exp B):=by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' B).hasSum
  exact h.unique (by simpa [mul_smul_comm] using hb.mul_left X)

noncomputable def commCLM (B:R):R→L[ℂ] R:=leftCLM B-rightCLM B

theorem commCLM_apply (B X:R) : commCLM B X=B*X-X*B:=rfl

theorem commCLM_smul (t:ℂ) (B:R) : commCLM (t • B)=t • commCLM B:=by
  ext X
  simp [commCLM_apply,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem commCLM_exp (B X:R) : NormedSpace.exp (commCLM B) X=NormedSpace.exp B*X*NormedSpace.exp (-B) := by
  letI : NormedAlgebra ℚ (R →L[ℂ] R) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hr:-rightCLM B=rightCLM (-B):=by ext X; simp [rightCLM_apply,mul_neg]
  rw [commCLM,sub_eq_add_neg,NormedSpace.exp_add_of_commute (left_right_CLM_commute B).neg_right,
    ContinuousLinearMap.mul_apply,hr,rightCLM_exp,leftCLM_exp,mul_assoc]

end
end YangEvenCuts
