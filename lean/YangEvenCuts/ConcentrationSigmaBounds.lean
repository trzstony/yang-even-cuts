import YangEvenCuts.ConcentrationScale

namespace YangEvenCuts
noncomputable def concentrationConstant : ℝ :=
  48*Real.exp 1/(orderedRadius*Real.sqrt (2/3))

theorem concentrationConstant_pos : 0<concentrationConstant := by
  unfold concentrationConstant
  exact div_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (mul_pos orderedRadius_pos (Real.sqrt_pos.2 (by norm_num)))

theorem concentration_scale_constants {r:ℕ} (hr:0<r) (K:ℝ) (hK:1≤K) :
    16/concentrationU r K=16*concentrationConstant*concentrationSigma r K ∧
    (10000/concentrationU r K)^2=(10000*concentrationConstant)^2*(concentrationSigma r K)^2 := by
  have h := concentrationU_inv_scale hr K hK
  change (concentrationU r K)⁻¹=concentrationConstant*concentrationSigma r K at h
  constructor
  · rw [div_eq_mul_inv,h]; ring
  · rw [div_eq_mul_inv,h]; ring

end YangEvenCuts
