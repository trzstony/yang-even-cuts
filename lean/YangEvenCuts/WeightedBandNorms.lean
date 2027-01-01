import YangEvenCuts.SpectralDiagAlgebra
import YangEvenCuts.DCommExponential

/-! Actual weighted band multipliers and Schur summation. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def gramDHalf (A:EndOp E) := spectralDiag A (fun z => Real.sqrt (Real.sqrt z))
noncomputable def gramDHalfInv (A:EndOp E) := spectralDiag A (fun z => (Real.sqrt (Real.sqrt z))⁻¹)

theorem gramDHalf_sq (A:EndOp E) : gramDHalf A*gramDHalf A=gramD A := by
  unfold gramDHalf gramD
  rw [spectralDiag_mul]
  apply spectralDiag_congr
  intro i
  exact Real.mul_self_sqrt (Real.sqrt_nonneg _)

theorem gramDHalf_inverse (A:EndOp E) : gramDHalf A*gramDHalfInv A=1 := by
  unfold gramDHalf gramDHalfInv
  rw [spectralDiag_mul,← spectralDiag_one A]
  apply spectralDiag_congr
  intro i
  exact mul_inv_cancel₀ (Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (by linarith [gramEigenvalues_nonneg A i]))).ne'

theorem gramDHalfInv_inverse (A:EndOp E) : gramDHalfInv A*gramDHalf A=1 := by
  unfold gramDHalfInv gramDHalf
  rw [spectralDiag_mul,← spectralDiag_one A]
  apply spectralDiag_congr
  intro i
  exact inv_mul_cancel₀ (Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (by linarith [gramEigenvalues_nonneg A i]))).ne'

theorem sqrt_band_bounds (j z:ℝ) (hj:1≤j) (h1:j^2≤z) (h2:z<(j+1)^2) :
    j≤Real.sqrt z ∧ Real.sqrt z≤j+1 := by
  have h := Real.sqrt_le_sqrt h1
  have hh := Real.sqrt_le_sqrt h2.le
  rw [Real.sqrt_sq (by linarith : 0≤j)] at h
  rw [Real.sqrt_sq (by linarith : 0≤j+1)] at hh
  exact ⟨h,hh⟩

theorem gramDHalf_band_norm (A:EndOp E) (j:ℝ) (hj:1≤j) (x:E) (hx:x∈gramBand A j) :
    ‖gramDHalf A x‖≤Real.sqrt (j+1)*‖x‖ := by
  unfold gramDHalf
  apply spectralDiag_band_norm A _ j _ (by positivity) _ x hx
  intro z h1 h2
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (sqrt_band_bounds j z hj h1 h2).2

theorem gramDHalfInv_band_norm (A:EndOp E) (j:ℝ) (hj:1≤j) (x:E) (hx:x∈gramBand A j) :
    ‖gramDHalfInv A x‖≤(Real.sqrt j)⁻¹*‖x‖ := by
  unfold gramDHalfInv
  apply spectralDiag_band_norm A _ j _ (by positivity) _ x hx
  intro z h1 h2
  rw [abs_of_nonneg (by positivity)]
  have h := Real.sqrt_le_sqrt (sqrt_band_bounds j z hj h1 h2).1
  have hp : 0<Real.sqrt j := Real.sqrt_pos_of_pos (by linarith)
  exact (inv_le_inv₀ (hp.trans_le h) hp).mpr h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
theorem spectral_sandwich_band_bound (A X:EndOp E) (f g:ℝ→ℝ) (k j F G C:ℝ)
    (hF:0≤F) (hG:0≤G) (hC:0≤C)
    (hf:∀ y:E,y∈gramBand A k → ‖spectralDiag A f y‖≤F*‖y‖)
    (hg:∀ y:E,y∈gramBand A j → ‖spectralDiag A g y‖≤G*‖y‖)
    (hX:∀ y:gramBand A j, ‖bandBlock A k j X y‖≤C*‖y‖)
    (x:gramBand A j) :
    ‖bandBlock A k j (spectralDiag A f*X*spectralDiag A g) x‖≤F*C*G*‖x‖ := by
  let y : gramBand A j := ⟨spectralDiag A g x,spectralDiag_band_mem A g j x x.property⟩
  let z := bandBlock A k j X y
  have he : (bandBlock A k j (spectralDiag A f*X*spectralDiag A g) x:E)=spectralDiag A f (z:E) := by
    simp only [bandBlock_apply,mul_apply_eq_comp,spectralDiag_commutes_proj]
    rfl
  change ‖(bandBlock A k j (spectralDiag A f*X*spectralDiag A g) x:E)‖≤_
  rw [he]
  have h1 := hf z z.property
  have h2 := hX y
  have h3 := hg x x.property
  calc
    _ ≤ F*‖z‖ := h1
    _ ≤ F*(C*‖y‖) := mul_le_mul_of_nonneg_left h2 hF
    _ ≤ F*(C*(G*‖x‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 hC) hF
    _ = _ := by ring

theorem weighted_ratio_bound (k j:ℝ) (hk:1≤k) (hj:1≤j) :
    Real.sqrt (k+1)*(Real.sqrt j)⁻¹≤|k-j|+2 := by
  have hp : 0<Real.sqrt j := Real.sqrt_pos_of_pos (by linarith)
  have hR : 1≤Real.sqrt j := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hj
  have hr : k+1≤(|k-j|+2)*j := by
    have hab := le_abs_self (k-j)
    nlinarith [mul_nonneg (abs_nonneg (k-j)) (show 0≤j-1 by linarith)]
  have hsq : (Real.sqrt (k+1))^2≤((|k-j|+2)*Real.sqrt j)^2 := by
    rw [Real.sq_sqrt (by linarith : 0≤k+1),mul_pow,Real.sq_sqrt (by linarith : 0≤j)]
    have h : |k-j|+2≤(|k-j|+2)^2 := by nlinarith [abs_nonneg (k-j)]
    exact hr.trans (mul_le_mul_of_nonneg_right h (by linarith))
  have hh := le_of_sq_le_sq hsq (by positivity)
  rwa [← div_eq_mul_inv,div_le_iff₀ hp] 

theorem weighted_letter_near_ratio (k j:ℝ) (hk:1≤k) (hj:1≤j) (h:|k-j|≤1) :
    (Real.sqrt k)⁻¹*(j+1)*(Real.sqrt j)⁻¹≤3 := by
  have hk' : 0<Real.sqrt k := Real.sqrt_pos_of_pos (by linarith)
  have hj' : 0<Real.sqrt j := Real.sqrt_pos_of_pos (by linarith)
  have hab := neg_le_of_abs_le h
  have hjk : j≤k+1 := by linarith
  have hprod : (j+1)^2≤9*(k*j) := by
    nlinarith [mul_nonneg (show 0≤k-1 by linarith) (show 0≤j-1 by linarith),
      mul_le_mul_of_nonneg_right hjk (show 0≤j by linarith),
      mul_nonneg (show 0≤j-1 by linarith) (show 0≤j+1 by linarith)]
  have hh : j+1≤3*(Real.sqrt k*Real.sqrt j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith : 0≤k),Real.sq_sqrt (by linarith : 0≤j)]
    norm_num
    exact hprod
  calc
    _ = (j+1)/(Real.sqrt k*Real.sqrt j) := by rw [div_eq_mul_inv,mul_inv]; ring
    _ ≤ 3 := (div_le_iff₀ (mul_pos hk' hj')).mpr hh

end
end YangEvenCuts
