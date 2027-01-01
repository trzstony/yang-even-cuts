import YangEvenCuts.TransportPolarIdentities
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem subset_sqrt_diff (t c:ℝ) (ht:0≤t) (hc:0<c):
    |Real.sqrt t-c|≤|t-c^2|/c:=by
  have he:t-c^2=(Real.sqrt t-c)*(Real.sqrt t+c):=by nlinarith [Real.sq_sqrt ht]
  rw [he,abs_mul,abs_of_nonneg (by positivity :0≤Real.sqrt t+c)]
  apply (le_div_iff₀ hc).mpr
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg t]) (abs_nonneg _)

theorem subset_abs_residual (A:EndOp E) (x:E) (c:ℝ) (hc:0<c):
    ‖transportAbs A x-(c:ℂ) • x‖≤‖(star A*A) x-((c^2:ℝ):ℂ) • x‖/c:=by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow]
  let B:=gramBasis A
  rw [←B.repr.norm_map (transportAbs A x-(c:ℂ) • x),←B.repr.norm_map ((star A*A) x-((c^2:ℝ):ℂ) • x),
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  change ‖(B.repr (transportAbs A x-(c:ℂ) • x)) i‖^2≤‖(B.repr ((star A*A) x-((c^2:ℝ):ℂ) • x)) i‖^2/c^2
  unfold B transportAbs
  rw [transport_gram_diag,map_sub,map_sub,map_smul,map_smul,PiLp.sub_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.smul_apply,
    spectralDiag_repr,spectralDiag_repr,add_sub_cancel_right]
  let t:=gramEigenvalues A i
  let z:ℂ:=(gramBasis A).repr x i
  change ‖(Real.sqrt t:ℂ)*z-(c:ℂ)*z‖^2≤‖(t:ℂ)*z-((c^2:ℝ):ℂ) * z‖^2/c^2
  rw [show (Real.sqrt t:ℂ)*z-(c:ℂ)*z=((Real.sqrt t-c:ℝ):ℂ)*z by push_cast; ring,
      show (t:ℂ)*z-((c^2:ℝ):ℂ) * z=((t-c^2:ℝ):ℂ)*z by push_cast; ring,
      norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow]
  have H:=pow_le_pow_left₀ (abs_nonneg _) (subset_sqrt_diff t c (gramEigenvalues_nonneg A i) hc) 2
  rw [div_pow] at H
  exact (mul_le_mul_of_nonneg_right H (sq_nonneg ‖z‖)).trans_eq (by ring)

theorem subset_polar_approx (A:EndOp E) (x y:E) (b:ℂ) (hb:0<‖b‖)
    (e f:ℝ) (he:‖A x-b • y‖≤e)
    (hf:‖(star A*A) x-((‖b‖^2:ℝ):ℂ) • x‖≤f):
    ‖transportPolar A x-(b/(‖b‖:ℂ)) • y‖≤(e+f/‖b‖)/‖b‖:=by
  let c:=‖b‖
  let U:=transportPolar A
  have hfact:A x=U (transportAbs A x):=by
    rw [←mul_apply_eq_comp,transport_polar_factor]
  have h1:‖A x-(c:ℂ) • U x‖≤f/c:=by
    rw [hfact,←map_smul,←map_sub]
    exact (transportPolar_contract A _).trans ((subset_abs_residual A x c hb).trans (div_le_div_of_nonneg_right hf hb.le))
  have hc:(c:ℂ)≠0:=by exact_mod_cast hb.ne'
  have h2:(c:ℂ) • (U x-(b/(c:ℂ)) • y)=(c:ℂ) • U x-b • y:=by
    rw [smul_sub,smul_smul]
    congr 1
    field_simp
  have h3:(c:ℂ) • U x-b • y=(A x-b • y)-(A x-(c:ℂ) • U x):=by abel
  have H:‖(c:ℂ) • (U x-(b/(c:ℂ)) • y)‖≤e+f/c:=by
    rw [h2,h3]
    exact (norm_sub_le _ _).trans (add_le_add he h1)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at H
  exact (le_div_iff₀ hb).mpr (by linarith only [H])

theorem subset_polar_star_approx (A:EndOp E) (x y:E) (b:ℂ) (hb:0<‖b‖)
    (e f:ℝ) (he:‖star A y-star b • x‖≤e)
    (hf:‖(A*star A) y-((‖b‖^2:ℝ):ℂ) • y‖≤f):
    ‖star (transportPolar A) y-(star b/(‖b‖:ℂ)) • x‖≤(e+f/‖b‖)/‖b‖:=by
  have H:=subset_polar_approx (star A) y x (star b) (by simpa using hb) e f he (by simpa only [star_star,norm_star] using hf)
  rw [transportPolar_adjoint]
  simpa only [norm_star] using H

end
end YangEvenCuts
