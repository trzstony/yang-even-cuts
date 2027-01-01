import YangEvenCuts.TransportComparison
import YangEvenCuts.TransportIterate
import YangEvenCuts.TransportRhoEntropy
namespace YangEvenCuts
set_option maxHeartbeats 350000

noncomputable def transportIterationCoefficient:ℝ:=2*transportComparisonConstant
noncomputable def transportTerminalConstant:ℝ:=4*Real.exp 2
noncomputable def transportNearConstant:ℝ:=2*transportIterationCoefficient+transportIterationCoefficient^1100*transportTerminalConstant

theorem transportIterationCoefficient_pos:0<transportIterationCoefficient:=by
  unfold transportIterationCoefficient transportComparisonConstant
  positivity [transportPhysicalConstant_pos]

theorem transportNearConstant_pos:0<transportNearConstant:=by
  unfold transportNearConstant transportTerminalConstant
  positivity [transportIterationCoefficient_pos]

theorem transport_iteration_rate (r a:ℕ) (hr:0<r) (ha:(r:ℝ)/2≤(a:ℝ)):
    transportComparisonConstant*(a:ℝ)^(-(1/4000:ℝ))≤
      transportIterationCoefficient*(r:ℝ)^(-(1/4000:ℝ)):=by
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have hC:0≤transportComparisonConstant:=by unfold transportComparisonConstant; positivity [transportPhysicalConstant_pos]
  have hscale:(r:ℝ)/2>0:=by positivity
  have hpow:(a:ℝ)^(-(1/4000:ℝ))≤((r:ℝ)/2)^(-(1/4000:ℝ)):=
    Real.rpow_le_rpow_of_nonpos hscale ha (by norm_num)
  have h₂:((1/2:ℝ))^(-(1/4000:ℝ))≤2:=by
    rw [show (1/2:ℝ)=2⁻¹ by norm_num,←Real.rpow_neg_one,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    calc
      _≤(2:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _=2:=Real.rpow_one _
  have h':((r:ℝ)/2)^(-(1/4000:ℝ))≤2*(r:ℝ)^(-(1/4000:ℝ)):=by
    rw [show (r:ℝ)/2=(1/2:ℝ)*r by ring,Real.mul_rpow (by norm_num) hr0.le]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  exact (mul_le_mul_of_nonneg_left (hpow.trans h') hC).trans_eq (by unfold transportIterationCoefficient; ring)

theorem transport_terminal_entropy (r a b c:ℕ) (hr:0<r) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hua:(a:ℝ)≤2*r):
    transportRho a b c≤transportTerminalConstant*(r:ℝ)^(1/4:ℝ):=by
  have hp:(a:ℝ)^(1/4:ℝ)≤(2*(r:ℝ))^(1/4:ℝ):=Real.rpow_le_rpow (by positivity) hua (by norm_num)
  rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) (by positivity)] at hp
  have h₂:(2:ℝ)^(1/4:ℝ)≤2:=by
    calc
      _≤(2:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _=2:=Real.rpow_one _
  have H:=hp.trans (mul_le_mul_of_nonneg_right h₂ (by positivity:0≤(r:ℝ)^(1/4:ℝ)))
  unfold transportTerminalConstant
  exact (transportRho_entropy a b c ha hab hbc).trans ((mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring))

theorem transport_iteration_small :∃ N:ℕ,1≤N ∧ ∀ r:ℕ,N≤r →
    transportIterationCoefficient*(r:ℝ)^(-(1/4000:ℝ))≤1/2:=by
  obtain ⟨N,hN⟩:=pairMode_pow_cutoff (1/4000) (2*transportIterationCoefficient) (by norm_num)
    (by positivity [transportIterationCoefficient_pos])
  refine ⟨N+1,by omega,?_⟩
  intro r hr
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  rw [Real.rpow_neg hr0.le,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [hN r (by omega)]
end YangEvenCuts
