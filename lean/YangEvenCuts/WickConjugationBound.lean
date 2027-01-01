import YangEvenCuts.WickConjugationSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickCLM_conjugate_majorant (B X:WickOp d) (α C K:ℝ) (hα:0≤α) (hC:0≤C) (hK:0≤K)
    (ξ:Reused.Fk (Fin d)) (hbound:∀ k:ℕ,‖((wickCommLinear B)^k) X ξ‖≤C*K^k) :
    ‖((NormedSpace.exp ((α:ℂ) • wickCLM B)*wickCLM X*
        NormedSpace.exp ((-(α:ℂ)) • wickCLM B)) ξ)‖≤C*Real.exp (α*K) := by
  have hh:HasSum (fun k:ℕ=>(k.factorial:ℝ)⁻¹*(α*K)^k) (Real.exp (α*K)):=by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (α*K)).hasSum
  apply (wickCLM_conjugate_series B X α ξ).norm_le_of_bounded (hh.mul_left C)
  intro k
  rw [norm_smul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα]
  calc
    _ ≤ ((k.factorial:ℝ)⁻¹*α^k)*(C*K^k):=
      mul_le_mul_of_nonneg_left (hbound k) (by positivity)
    _ = _:=by rw [mul_pow]; ring

end
end YangEvenCuts
