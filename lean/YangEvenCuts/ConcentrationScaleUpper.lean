import YangEvenCuts.ConcentrationScale

namespace YangEvenCuts
theorem concentrationU_le_R {r:ℕ} (hr:0<r) (K:ℝ) (hK:1≤K) (R:ℝ)
    (hR:2*(r:ℝ)/3≤R) : concentrationU r K≤8*Real.sqrt R := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hR' : 0<R := by linarith
  have hrad : orderedRadius≤1/2 := min_le_left _ _
  have hA := concentrationA_radius hr R hR
  have hA' := (div_le_iff₀ (Real.sqrt_pos.2 hR')).mp hA
  have hA'' : concentrationA r≤Real.sqrt R := by
    have h := mul_le_mul_of_nonneg_right hrad (Real.sqrt_nonneg R)
    linarith [Real.sqrt_nonneg R]
  have hD : 1≤24*Real.exp 1*(1+Real.log K) := by
    have hlog := Real.log_nonneg hK
    have hexp := Real.add_one_le_exp (1:ℝ)
    have h : 24*Real.exp 1≤24*Real.exp 1*(1+Real.log K) := by
      have hh := mul_le_mul_of_nonneg_left (by linarith : 1≤1+Real.log K)
        (show 0≤24*Real.exp 1 by positivity)
      simpa using hh
    linarith [Real.sqrt_nonneg R]
  have hU : concentrationU r K≤concentrationA r := by
    unfold concentrationU
    apply (div_le_iff₀ (by linarith : 0<24*Real.exp 1*(1+Real.log K))).mpr
    simpa using mul_le_mul_of_nonneg_left hD (concentrationA_pos hr).le
  linarith [Real.sqrt_nonneg R]
end YangEvenCuts
