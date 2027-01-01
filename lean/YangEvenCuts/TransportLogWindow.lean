import YangEvenCuts.TransportSpectralSymbol
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem transport_exp_half_log (a:ℝ) (ha:0<a):Real.exp (Real.log a/2)=Real.sqrt a:=by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [pow_two,←Real.exp_add,show Real.log a/2+Real.log a/2=Real.log a by ring,
      Real.exp_log ha,Real.sq_sqrt ha.le]
  · apply le_of_sq_le_sq _ (Real.exp_nonneg _)
    rw [Real.sq_sqrt ha.le,pow_two,←Real.exp_add,show Real.log a/2+Real.log a/2=Real.log a by ring,Real.exp_log ha]

theorem transport_log_window (a eps:ℝ) (he:0≤eps) (he1:eps≤1/2)
    (ha:1-eps≤a) (hb:a≤1+eps):|Real.log a/2|≤eps:=by
  have ha0:0<a:=by linarith
  have hupper:=Real.log_le_sub_one_of_pos ha0
  have hlower:=Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
  rw [Real.log_inv] at hlower
  have hinv:a⁻¹-1≤2*eps:=by
    rw [←one_div,sub_le_iff_le_add,div_le_iff₀ ha0]
    have hh:=mul_le_mul_of_nonneg_left ha (show 0≤2*eps+1 by linarith)
    nlinarith [mul_nonneg he (show 0≤1-2*eps by linarith)]
  apply abs_le.mpr
  constructor <;> linarith

theorem transport_log_difference (a b eps:ℝ) (he:0≤eps) (he1:eps≤1/2)
    (ha:1-eps≤a) (ha':a≤1+eps) (hb:1-eps≤b) (hb':b≤1+eps):
    |Real.log a/2-Real.log b/2|≤2*eps:=by
  have h₁:=transport_log_window a eps he he1 ha ha'
  have h₂:=transport_log_window b eps he he1 hb hb'
  exact (abs_sub _ _).trans (by linarith)

section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem transportSymbol_inv_root_bound (A:EndOp E) (R eps:ℝ) (heps:eps≤1/2) (x:E)
    (hx:pairCentralProj A R eps x=x):
    ‖transportSymbol A (fun z=>(Real.exp (-Real.log ((z-1)/R)/2):ℂ)) x‖≤2*‖x‖:=by
  apply transportSymbol_norm A _ x 2 (by norm_num)
  intro i hi
  have hh:=congrArg (fun y:E=>(gramBasis A).repr y i) hx
  rw [pairCentralProj_repr] at hh
  by_cases h:1-eps≤gramEigenvalues A i/R ∧ gramEigenvalues A i/R≤1+eps
  · rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),
      show -Real.log (gramEigenvalues A i/R)/2= -(Real.log (gramEigenvalues A i/R)/2) by ring,
      Real.exp_neg,transport_exp_half_log _ (by linarith [h.1])]
    rw [←one_div,div_le_iff₀ (Real.sqrt_pos.2 (by linarith [h.1]))]
    have hs:1/2≤Real.sqrt (gramEigenvalues A i/R):=(Real.le_sqrt (by norm_num) (by linarith [h.1])).2 (by linarith [h.1])
    linarith
  · rw [if_neg h] at hh
    exact (hi hh.symm).elim

theorem transportExtendedRoot_exp_generic (A:EndOp E) (R eps c:ℝ)
    (heps:eps≤1/2) (x:E) (hx:pairCentralProj A R eps x=x):
    spectralDiag A (fun z=>if 1-eps≤(z-1)/R ∧ (z-1)/R≤1+eps then c*Real.sqrt ((z-1)/R) else 1) x=
      (c:ℂ) • transportSymbol A (fun z=>(Real.exp (Real.log ((z-1)/R)/2):ℂ)) x:=by
  apply (gramBasis A).repr.injective
  ext i
  rw [spectralDiag_repr,map_smul,PiLp.smul_apply,transportSymbol_repr,smul_eq_mul]
  simp only [add_sub_cancel_right]
  have hh:=congrArg (fun y:E=>(gramBasis A).repr y i) hx
  rw [pairCentralProj_repr] at hh
  by_cases h:1-eps≤gramEigenvalues A i/R ∧ gramEigenvalues A i/R≤1+eps
  · rw [if_pos h,transport_exp_half_log _ (by linarith [h.1]),Complex.ofReal_mul,mul_assoc]
  · rw [if_neg h] at hh
    rw [←hh,mul_zero,mul_zero,mul_zero]
end

end YangEvenCuts
