import YangEvenCuts.ExpDuhamel
import YangEvenCuts.DCommExponential

/-! Exponential commutator on a spectral block, both signs of the
exponential parameter. The scalar integration bound depends only on
the two bands, not their dimension. -/
namespace YangEvenCuts
open scoped BigOperators Interval
open MeasureTheory Set
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem expGram_band_norm_abs (A:EndOp E) (u j:ℝ) (hj:1≤j) (x:E) (hx:x∈gramBand A j) :
    ‖expGram A u x‖≤Real.exp (|u| *(j+1))*‖x‖ := by
  have hsq : ‖expGram A u x‖^2≤(Real.exp (|u| *(j+1))*‖x‖)^2 := by
    rw [← (gramBasis A).repr.norm_map (expGram A u x),← (gramBasis A).repr.norm_map x,
      EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [expGram,spectralDiag_repr,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _),mul_pow]
    by_cases hi : j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
    · have h := Real.sqrt_le_sqrt hi.2.le
      rw [Real.sqrt_sq (by linarith : 0≤j+1)] at h
      have h' : u*Real.sqrt (gramEigenvalues A i+1)≤|u| *(j+1) :=
        (mul_le_mul_of_nonneg_right (le_abs_self u) (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h (abs_nonneg _))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr h') 2) (sq_nonneg _)
    · rw [hx i hi,norm_zero]; simp
  exact le_of_sq_le_sq hsq (by positivity)

theorem expGram_commutes_proj (A:EndOp E) (u k:ℝ) (x:E) :
    bandProj A k (expGram A u x)=expGram A u (bandProj A k x) :=
  spectralDiag_commutes_proj A _ k x

theorem expGram_projected_comm (A X:EndOp E) (u k:ℝ) :
    opComm (expGram A u) (bandProj A k*X)=bandProj A k * opComm (expGram A u) X := by
  have h : expGram A u * bandProj A k=bandProj A k * expGram A u := by
    ext x
    exact (expGram_commutes_proj A u k x).symm
  unfold opComm
  calc
    _ = (expGram A u * bandProj A k)*X-bandProj A k*(X*expGram A u) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem gramD_projected_comm (A X:EndOp E) (k:ℝ) :
    opComm (gramD A) (bandProj A k*X)=bandProj A k * opComm (gramD A) X := by
  have h : gramD A * bandProj A k=bandProj A k * gramD A := by
    ext x
    exact (spectralDiag_commutes_proj A Real.sqrt k x).symm
  unfold opComm
  calc
    _ = (gramD A * bandProj A k)*X-bandProj A k*(X*gramD A) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem abs_between_sum (u v:ℝ) (hv:v∈uIcc 0 u) : |u-v|+|v|=|u| := by
  rcases le_total 0 u with hu|hu
  · rw [uIcc_of_le hu] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr hv.2),abs_of_nonneg hv.1,abs_of_nonneg hu]
    ring
  · rw [uIcc_of_ge hu] at hv
    rw [abs_of_nonpos (sub_nonpos.mpr hv.1),abs_of_nonpos hv.2,abs_of_nonpos hu]
    ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
theorem expGram_block_comm_bound (A X:EndOp E) (k j:ℝ) (hk:1≤k) (hj:1≤j)
    (C:ℝ) (hC:0≤C)
    (hX : ∀ y:gramBand A j, ‖bandBlock A k j (opComm (gramD A) X) y‖≤C*‖y‖)
    (u:ℝ) (x:gramBand A j) :
    ‖bandBlock A k j (opComm (expGram A u) X) x‖≤
      |u| *Real.exp (|u| *(1+max k j))*C*‖x‖ := by
  let Y := bandProj A k*X
  let f := fun v:ℝ => expGram A (u-v) ((opComm (gramD A) Y) (expGram A v x))
  have he : (∫ v in 0..u,f v)=bandProj A k ((opComm (expGram A u) X) x) := by
    have hh := expGram_comm_integral A Y (x:E) u
    rw [expGram_projected_comm,mul_apply_eq_comp] at hh
    exact hh
  have hnorm (v:ℝ) (hv:v∈uIoc 0 u) :
      ‖f v‖≤Real.exp (|u| *(1+max k j))*C*‖(x:E)‖ := by
    let z := expGram A v (x:E)
    have hz : z∈gramBand A j := expGram_band_mem A v j x x.property
    let w := bandProj A k ((opComm (gramD A) X) z)
    have hw : w∈gramBand A k := bandProj_mem A k _
    have h1 : ‖w‖≤C*‖z‖ := hX ⟨z,hz⟩
    have h2 : ‖z‖≤Real.exp (|v| *(j+1))*‖(x:E)‖ := expGram_band_norm_abs A v j hj x x.property
    have h3 : ‖expGram A (u-v) w‖≤Real.exp (|u-v| *(k+1))*‖w‖ := expGram_band_norm_abs A (u-v) k hk w hw
    have h4 : f v=expGram A (u-v) w := by
      unfold f Y w z
      rw [gramD_projected_comm,mul_apply_eq_comp]
    rw [h4]
    have hExp : Real.exp (|u-v| *(k+1))*Real.exp (|v| *(j+1)) ≤ Real.exp (|u| *(1+max k j)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hK : k+1≤1+max k j := by linarith [le_max_left k j]
      have hJ : j+1≤1+max k j := by linarith [le_max_right k j]
      have h := add_le_add (mul_le_mul_of_nonneg_left hK (abs_nonneg (u-v)))
        (mul_le_mul_of_nonneg_left hJ (abs_nonneg v))
      rw [← add_mul,abs_between_sum u v (uIoc_subset_uIcc hv)] at h
      exact h
    calc
      _ ≤ Real.exp (|u-v| *(k+1))*‖w‖ := h3
      _ ≤ Real.exp (|u-v| *(k+1))*(C*(Real.exp (|v| *(j+1))*‖(x:E)‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC)) (Real.exp_nonneg _)
      _ = (Real.exp (|u-v| *(k+1))*Real.exp (|v| *(j+1)))*C*‖(x:E)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp hC) (norm_nonneg _)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [he,sub_zero] at hh
  change ‖bandProj A k ((opComm (expGram A u) X) x)‖≤_
  exact hh.trans (by ring_nf; exact le_rfl)

#print axioms expGram_block_comm_bound
end
end YangEvenCuts
