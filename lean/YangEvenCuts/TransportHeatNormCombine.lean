import YangEvenCuts.TransportDerivativeNumeric
namespace YangEvenCuts
set_option maxHeartbeats 300000
theorem transport_heat_norm_combine (W₁ W₂ D11 D12 D21 D22:ℂ) (a b c t σ τ L₁ L₂ A₁ A₂:ℝ)
    (ht:0<t) (hσ:0<σ) (hτ:0<τ) (ha:a^2=σ^2) (hc:b^2+c^2=τ^2)
    (hC:|a*b|≤σ*τ) (hL₁:0≤L₁) (hL₂:0≤L₂) (hA₁:0≤A₁) (hA₂:0≤A₂)
    (hW₁:‖W₁‖≤σ*A₁) (hW₂:‖W₂‖≤τ*A₂)
    (h11:‖D11‖≤L₁*A₁) (h12:‖D12‖≤L₁*A₂) (h21:‖D21‖≤L₂*A₁) (h22:‖D22‖≤L₂*A₂)
    (h₁:t*σ*L₁≤transportDerivativeCost) (h₂:t*τ*L₂≤transportDerivativeCost):
    ‖W₁+W₂-t • (a^2 • D11+(a*b) • D12+(a*b) • D21+(b^2+c^2) • D22)‖≤
      (1+2*transportDerivativeCost)*(σ*A₁+τ*A₂):=by
  have htri:‖W₁+W₂-t • (a^2 • D11+(a*b) • D12+(a*b) • D21+(b^2+c^2) • D22)‖≤
    σ*A₁+τ*A₂+t*(σ^2*(L₁*A₁)+|a*b| *(L₁*A₂)+|a*b| *(L₂*A₁)+τ^2*(L₂*A₂)):=by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hW₁ hW₂)) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    apply mul_le_mul_of_nonneg_left _ ht.le
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a),ha]
      exact mul_le_mul_of_nonneg_left h11 (sq_nonneg _)
    · rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h12 (abs_nonneg _)
    · rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h21 (abs_nonneg _)
    · rw [norm_smul,Real.norm_eq_abs,hc,abs_of_nonneg (sq_nonneg τ)]
      exact mul_le_mul_of_nonneg_left h22 (sq_nonneg _)
  exact htri.trans (transport_derivative_combine σ τ t (a*b) L₁ L₂ A₁ A₂ transportDerivativeCost hσ hτ ht hC hL₁ hL₂ hA₁ hA₂ h₁ h₂)
end YangEvenCuts
