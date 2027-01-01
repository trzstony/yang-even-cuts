import YangEvenCuts.TransportCentralJoint
import Mathlib.Analysis.SpecialFunctions.Complex.Log
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

-- Complex spectral multipliers, with the same Gram eigenbasis as the real calculus.
noncomputable def transportSymbol (A:EndOp E) (f:ℝ→ℂ):EndOp E :=
  spectralDiag A (fun z=>(f z).re)+(Complex.I:ℂ) • spectralDiag A (fun z=>(f z).im)

theorem transportSymbol_repr (A:EndOp E) (f:ℝ→ℂ) (x:E) (i:Fin (Module.finrank ℂ E)):
    (gramBasis A).repr (transportSymbol A f x) i =
      f (gramEigenvalues A i+1)*(gramBasis A).repr x i := by
  rw [transportSymbol,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,
    spectralDiag_repr,spectralDiag_repr,smul_eq_mul]
  rw [←mul_assoc,←add_mul]
  congr 1
  rw [mul_comm Complex.I,Complex.re_add_im]

theorem transportSymbol_mul (A:EndOp E) (f g:ℝ→ℂ):
    transportSymbol A f*transportSymbol A g=transportSymbol A (fun z=>f z*g z):=by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [mul_apply_eq_comp,transportSymbol_repr,transportSymbol_repr,transportSymbol_repr]
  ring

theorem transportSymbol_norm (A:EndOp E) (f:ℝ→ℂ) (x:E) (M:ℝ) (hM:0≤M)
    (hf:∀ i, (gramBasis A).repr x i≠0 → ‖f (gramEigenvalues A i+1)‖≤M):
    ‖transportSymbol A f x‖≤M*‖x‖:=by
  apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
  rw [←(gramBasis A).repr.norm_map (transportSymbol A f x),←(gramBasis A).repr.norm_map x,
    EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [transportSymbol_repr,norm_mul,mul_pow]
  by_cases h:(gramBasis A).repr x i=0
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i h) 2) (sq_nonneg _)

theorem transportSymbol_unitary (A:EndOp E) (f:ℝ→ℂ) (x:E)
    (hf:∀ i, ‖f (gramEigenvalues A i+1)‖=1):
    ‖transportSymbol A f x‖=‖x‖:=by
  apply le_antisymm
  · simpa using transportSymbol_norm A f x 1 zero_le_one (fun i _=>le_of_eq (hf i))
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [←(gramBasis A).repr.norm_map (transportSymbol A f x),←(gramBasis A).repr.norm_map x,
      EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [transportSymbol_repr,norm_mul,hf,one_mul]

theorem transportSymbol_commutes (A Q:EndOp E) (f:ℝ→ℂ)
    (h:Q*(alN A+1)=(alN A+1)*Q):Q*transportSymbol A f=transportSymbol A f*Q:=by
  unfold transportSymbol
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    spectralDiag_commutes_operator A Q _ h,spectralDiag_commutes_operator A Q _ h]

theorem transportSymbol_fixed (A Q:EndOp E) (f:ℝ→ℂ) (x:E)
    (h:Q*(alN A+1)=(alN A+1)*Q) (hx:Q x=x):Q (transportSymbol A f x)=transportSymbol A f x:=by
  have he:=congrArg (fun T:EndOp E=>T x) (transportSymbol_commutes A Q f h)
  change Q (transportSymbol A f x)=transportSymbol A f (Q x) at he
  rwa [hx] at he

theorem transportSymbol_central (A:EndOp E) (R eps:ℝ) (f:ℝ→ℂ) (x:E)
    (hx:pairCentralProj A R eps x=x):
    pairCentralProj A R eps (transportSymbol A f x)=transportSymbol A f x:=by
  apply (gramBasis A).repr.injective
  ext i
  rw [pairCentralProj_repr,transportSymbol_repr]
  have h:=congrArg (fun y:E=>(gramBasis A).repr y i) hx
  rw [pairCentralProj_repr] at h
  by_cases hc:1-eps≤gramEigenvalues A i/R ∧ gramEigenvalues A i/R≤1+eps
  · rw [if_pos hc]
  · rw [if_neg hc] at h ⊢
    rw [←h,mul_zero]

theorem transportSymbol_exp (A:EndOp E) (R u:ℝ) (x:E):
    ‖transportSymbol A (fun z=>Complex.exp (Complex.I*(u*(Real.log ((z-1)/R)/2):ℝ))) x‖=‖x‖:=by
  apply transportSymbol_unitary
  intro i
  rw [Complex.norm_exp]
  simp

end
end YangEvenCuts
