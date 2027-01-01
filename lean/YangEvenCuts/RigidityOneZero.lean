import YangEvenCuts.RigidityOneError
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_single_zero_l (m L:ℕ) (i:ℕ×ℕ) (hi:i∈rigidityLowBand m 1 L) (h0:i.2=0):i.1=1:=by
  have H:=rigidityLowBand_mem m 1 L i hi
  omega

theorem rigidity_single_z_error (r s t:ℕ) (hn:n=r+s+t) (hrs:r≤s) (hst:s≤t) (hs:0<s)
    (E y e:PlaneFock n) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (hy:sectorGradeSupport s y) (hy1:sectorSinglesDegree 1 y)
    (hee:sectorGradeSupport (r+s) e) (hee0:sectorSinglesDegree 0 e)
    (Δ:ℝ) (hΔ:0≤Δ) (H:(r:ℝ)/(s:ℝ)*‖y‖^2≤18*Δ):
    ‖Inner.inner ℂ e (wedgeFock E y)‖/Real.sqrt (yang r s t)≤
       Real.sqrt (1536*Real.exp 3)*‖E‖*‖e‖*Real.sqrt (18*Δ):=by
  have HC:=rigidity_shift_cost r s t 1 1 0 hn hrs hst hs (by decide) E y e he hy hee he1 hy1 hee0
  norm_num only [Nat.cast_one,div_one,pow_one,one_add_one_eq_two] at HC
  have H1:Real.sqrt ((r:ℝ)/(s:ℝ))*‖y‖≤Real.sqrt (18*Δ):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact H
  have H2:Real.sqrt ((r:ℝ)/(s:ℝ)*(1+1))=Real.sqrt 2*Real.sqrt ((r:ℝ)/(s:ℝ)):=by
    rw [←Real.sqrt_mul (by norm_num :0≤(2:ℝ))]
    congr 1
    ring
  have HC':Real.sqrt (768*Real.exp 3)*Real.sqrt ((r:ℝ)/(s:ℝ)*2)*‖E‖*‖y‖*‖e‖=
      Real.sqrt (1536*Real.exp 3)*‖E‖*‖e‖*(Real.sqrt ((r:ℝ)/(s:ℝ))*‖y‖):=by
    rw [show (2:ℝ)=1+1 by norm_num,H2]
    have HS:Real.sqrt (768*Real.exp 3)*Real.sqrt 2=Real.sqrt (1536*Real.exp 3):=by
      rw [←Real.sqrt_mul (by positivity :0≤768*Real.exp 3),show 768*Real.exp 3*2=1536*Real.exp 3 by ring]
    rw [←HS]
    ring
  refine HC.trans ?_
  rw [HC']
  exact mul_le_mul_of_nonneg_left H1 (by positivity)

end YangEvenCuts
