import YangEvenCuts.SubsetReturnRates
import YangEvenCuts.TransportHeatScale
namespace YangEvenCuts

theorem subset_inv_sqrt_cutoff (h:ℝ) (hh:0<h):
    ∃ N:ℕ,1≤N ∧ ∀ r:ℕ,N≤r→1/Real.sqrt (r:ℝ)≤h:=by
  let N:=⌈(1/h)^2⌉₊+1
  refine ⟨N,by omega,?_⟩
  intro r hr
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hs:0<Real.sqrt (r:ℝ):=Real.sqrt_pos.2 hr0
  have H:(1/h)^2≤(r:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(1/h)^2⌉₊≤r by omega))
  have H':1/h≤Real.sqrt (r:ℝ):=le_of_sq_le_sq (by rw [Real.sq_sqrt hr0.le]; exact H) hs.le
  have H'':1≤Real.sqrt (r:ℝ)*h:=(div_le_iff₀ hh).mp H'
  exact (div_le_iff₀ hs).mpr (by linarith only [H''])

theorem subset_small_power_cutoff (α C h:ℝ) (hα:0<α) (hC:0≤C) (hh:0<h):
    ∃ N:ℕ,1≤N ∧ ∀ r:ℕ,N≤r→C*(r:ℝ)^(-α)≤h:=by
  obtain ⟨N,hN⟩:=pairMode_pow_cutoff α (C/h) hα (by positivity)
  refine ⟨N+1,by omega,?_⟩
  intro r hr
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hp:0<(r:ℝ)^α:=by positivity
  rw [Real.rpow_neg hr0.le,←div_eq_mul_inv]
  have H:=((div_le_iff₀ hh).mp (hN r (by omega))).trans_eq (mul_comm _ _)
  exact (div_le_iff₀ hp).mpr H

end YangEvenCuts
