import YangEvenCuts.InverseGroupParity
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n d:ℕ}

theorem inverseOdd_damp_bound (x:Reused.Fk (Fin d)) (hx:InverseFixedParity 1 x) (z:ℝ) (hz:0 ≤ z):
    ‖inverseDamp z x‖^2 ≤ Real.exp (-z)*‖x‖^2:=by
  rw [inverseDamp_norm_sq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  by_cases h:S.card=0
  · have he:x S=0:=hx S (by simp [h])
    simp [he]
  · have h1:1 ≤ (S.card:ℝ):=by exact_mod_cast (show 1 ≤ S.card by omega)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left h1 hz]

theorem inverseToggle_objective_lower (i:Fin d) (z:ℝ) (hz:0 ≤ z) (x:Reused.Fk (Fin d)):
    Real.exp (-z)*‖inverseDamp z x‖^2 ≤ ‖inverseDamp z (majoranaPlus Reused.ann i x)‖^2:=by
  rw [inverseToggle_objective]
  have h:Real.exp (-z) ≤ Real.exp z:=Real.exp_le_exp.mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖Reused.ann i (inverseDamp z x)‖)]

theorem inverseParity_of_anticommute (A:InverseCLM n) (hA:inverseParityCLM n*A= -(A*inverseParityCLM n))
    (x:PlaneFock n) (hx:InverseFixedParity 0 x):InverseFixedParity 1 (A x):=by
  apply (inverseParityEigen _ _).2
  have H:=congrArg (fun B:InverseCLM n=>B x) hA
  change fockParity (2*n) (A x)= -(A (fockParity (2*n) x)) at H
  rw [(inverseParityEigen x 0).1 hx,pow_zero,one_smul] at H
  simpa using H

theorem inverse_preserving_optimizer (f:PlaneFock n) (hn:‖f‖=1) (hf:InverseFixedParity 0 f) (hd:0 < n)
    (B:ℝ) (hB:0 < B) (hB1:B ≤ 1/2):
    ∃ A:InverseCLM n,A∈inverseOperatorGroup n ∧ inverseParityCLM n*A=A*inverseParityCLM n ∧
      1-3*(1-inverseP f B) ≤ ‖inverseDamp B (A f)‖^2:=by
  obtain ⟨A,hA,hmax⟩:=inverseP_operator_attained f B
  rcases inverseOperatorGroup_parity A hA with h|h
  · refine ⟨A,hA,h,?_⟩
    rw [hmax]
    linarith [(inverseP_bounds f hn B hB.le).2.1]
  · have hodd:=inverseParity_of_anticommute A h f hf
    have hx:‖A f‖=1:=(inverseOperatorGroup_norm A hA f).trans hn
    have H:=inverseOdd_damp_bound (A f) hodd B hB.le
    rw [hmax,hx,one_pow,mul_one] at H
    have hBΔ:B ≤ 2*(1-inverseP f B):=by
      have he:Real.exp (-B) ≤ 1/(1+B):=by
        rw [Real.exp_neg,one_div]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp B])
      have he':B/2 ≤ 1-1/(1+B):=by
        have H1:0<1+B:=by linarith
        have he'':1-1/(1+B)=B/(1+B):=by field_simp; ring
        rw [he'']
        apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) H1).2
        nlinarith only [mul_nonneg hB.le (show 0 ≤ 1-B by linarith)]
      linarith
    let i:Fin (2*n):=⟨0,by omega⟩
    let T:InverseCLM n:=LinearMap.toContinuousLinearMap (majoranaPlus Reused.ann i)
    have hT:T∈inverseOperatorGroup n:=Submonoid.le_topologicalClosure _ (inverseOperatorMonoid_generator _ (InverseOrbitGenerator.toggle i))
    have hTanti:inverseParityCLM n*T= -(T*inverseParityCLM n):=by
      apply ContinuousLinearMap.ext
      intro y
      have H:=fockParity_majorana (d:=2*n) (Fin.castAdd (2*n) i)
      rw [majorana_left] at H
      exact congrArg (fun C:EndOp (PlaneFock n)=>C y) H
    have hcomm:inverseParityCLM n*(T*A)=(T*A)*inverseParityCLM n:=by
      rw [←mul_assoc,hTanti]
      ext y
      simp only [mul_apply_eq_comp,ContinuousLinearMap.neg_apply,map_neg]
      rw [show inverseParityCLM n (A y)= -(A (inverseParityCLM n y)) from congrArg (fun D:InverseCLM n=>D y) h,map_neg,neg_neg]
    refine ⟨T*A,Submonoid.mul_mem _ hT hA,hcomm,?_⟩
    have hcost:=inverseToggle_objective_lower i B hB.le (A f)
    rw [hmax] at hcost
    change 1-3*(1-inverseP f B) ≤ ‖inverseDamp B (majoranaPlus Reused.ann i (A f))‖^2
    have he:1-B ≤ Real.exp (-B):=by linarith [Real.add_one_le_exp (-B)]
    have Hp:= (inverseP_bounds f hn B hB.le)
    nlinarith only [hcost,mul_le_mul_of_nonneg_right he Hp.1,hBΔ,mul_nonneg hB.le (show 0 ≤ 1-inverseP f B by linarith [Hp.2.1])]

end YangEvenCuts
