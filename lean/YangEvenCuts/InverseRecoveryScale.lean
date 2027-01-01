import YangEvenCuts.InversePairedRecovery
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverse_recovery_log_scale (σ τ:ℝ) (hσ:0<σ) (hτ:0<τ) (hτ2:1/4 ≤ τ^2) (hcs:σ^2+τ^2=1):
    -Real.log τ ≤ 4*min (σ^2) (τ^2):=by
  have hτlo:1/2 ≤ τ:=by nlinarith
  have hτhi:τ ≤ 1:=by nlinarith [sq_nonneg σ]
  have hlog:=Real.one_sub_inv_le_log_of_pos hτ
  have h1:τ⁻¹-1 ≤ 4*σ^2:=by
    rw [←one_div,show 1/τ-1=(1-τ)/τ by field_simp]
    apply (div_le_iff₀ hτ).2
    have hh:0 ≤ 1-τ:=by linarith
    have hsq:1-τ ≤ σ^2:=by nlinarith only [hcs,mul_nonneg hτ.le hh]
    nlinarith only [hsq,mul_le_mul_of_nonneg_right hτlo (sq_nonneg σ),sq_nonneg σ]
  have h2:τ⁻¹-1 ≤ 4*τ^2:=by
    have h:τ⁻¹ ≤ 2:=by
      rw [←one_div]
      apply (div_le_iff₀ hτ).2
      linarith
    linarith only [h,hτ2]
  have h3: -Real.log τ ≤ 4*σ^2:=by linarith
  have h4: -Real.log τ ≤ 4*τ^2:=by linarith
  rcases le_total (σ^2) (τ^2) with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

end YangEvenCuts
