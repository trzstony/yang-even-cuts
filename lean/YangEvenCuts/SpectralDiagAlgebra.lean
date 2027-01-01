import YangEvenCuts.GramSquareRoot

/-! Finite spectral multiplier algebra and bandwise norm/quadratic bounds. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem spectralDiag_mul (A:EndOp E) (f g:ℝ→ℝ) :
    spectralDiag A f * spectralDiag A g=spectralDiag A (fun z => f z*g z) := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [mul_apply_eq_comp,spectralDiag_repr,spectralDiag_repr,spectralDiag_repr,Complex.ofReal_mul]
  ring

theorem spectralDiag_one (A:EndOp E) : spectralDiag A (fun _ => 1)=1 := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [spectralDiag_repr,one_apply_eq_self]
  norm_num

theorem spectralDiag_congr (A:EndOp E) {f g:ℝ→ℝ}
    (h:∀ i, f (gramEigenvalues A i+1)=g (gramEigenvalues A i+1)) :
    spectralDiag A f=spectralDiag A g := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [spectralDiag_repr,spectralDiag_repr,h]

theorem spectralDiag_add (A:EndOp E) (f g:ℝ→ℝ) :
    spectralDiag A f+spectralDiag A g=spectralDiag A (fun z => f z+g z) := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [LinearMap.add_apply,map_add,PiLp.add_apply,spectralDiag_repr,spectralDiag_repr,spectralDiag_repr,Complex.ofReal_add]
  ring

theorem spectralDiag_real_smul (A:EndOp E) (c:ℝ) (f:ℝ→ℝ) :
    (c:ℂ) • spectralDiag A f=spectralDiag A (fun z => c*f z) := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [LinearMap.smul_apply,map_smul,PiLp.smul_apply,spectralDiag_repr,spectralDiag_repr,Complex.ofReal_mul]
  simp [smul_eq_mul,mul_assoc]

theorem spectralDiag_band_mem (A:EndOp E) (f:ℝ→ℝ) (j:ℝ) (x:E) (hx:x∈gramBand A j) :
    spectralDiag A f x∈gramBand A j := by
  intro i hi
  rw [spectralDiag_repr,hx i hi,mul_zero]

theorem spectralDiag_band_norm (A:EndOp E) (f:ℝ→ℝ) (j M:ℝ) (hM:0≤M)
    (h:∀ z, j^2≤z → z<(j+1)^2 → |f z|≤M)
    (x:E) (hx:x∈gramBand A j) : ‖spectralDiag A f x‖≤M*‖x‖ := by
  have hsq : ‖spectralDiag A f x‖^2≤(M*‖x‖)^2 := by
    rw [← (gramBasis A).repr.norm_map (spectralDiag A f x),← (gramBasis A).repr.norm_map x,
      EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [spectralDiag_repr,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    by_cases hi : j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h _ hi.1 hi.2) 2) (sq_nonneg _)
    · rw [hx i hi,norm_zero]; simp
  exact le_of_sq_le_sq hsq (by positivity)

theorem spectralDiag_band_quad_lower (A:EndOp E) (f:ℝ→ℝ) (j m:ℝ)
    (h:∀ z, j^2≤z → z<(j+1)^2 → m≤f z)
    (x:E) (hx:x∈gramBand A j) :
    m*‖x‖^2≤(Inner.inner ℂ x (spectralDiag A f x)).re := by
  rw [spectralDiag_quadratic,← (gramBasis A).repr.norm_map x,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  by_cases hi : j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
  · exact mul_le_mul_of_nonneg_right (h _ hi.1 hi.2) (sq_nonneg _)
  · rw [hx i hi,norm_zero]; simp

set_option maxRecDepth 2048 in
noncomputable def bandDiag (A:EndOp E) (f:ℝ→ℝ) (j:ℝ) : EndOp (gramBand A j) :=
  ((spectralDiag A f).comp (gramBand A j).subtype).codRestrict (gramBand A j)
    (fun x => by change spectralDiag A f (x:E) ∈ gramBand A j; exact spectralDiag_band_mem A f j x x.property)

theorem bandDiag_apply (A:EndOp E) (f:ℝ→ℝ) (j:ℝ) (x:gramBand A j) :
    ((bandDiag A f j x : gramBand A j):E)=spectralDiag A f x := rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem bandDiag_comm_sum (A X:EndOp E) (f:ℝ→ℝ) (k j:ℝ) (x:gramBand A j) :
    bandDiag A f k (bandBlock A k j (opComm (spectralDiag A f) X) x)+
      bandBlock A k j (opComm (spectralDiag A f) X) (bandDiag A f j x)=
    bandBlock A k j (opComm (spectralDiag A (fun z => f z*f z)) X) x := by
  apply Subtype.ext
  simp only [Submodule.coe_add,bandDiag_apply,bandBlock_apply]
  rw [← spectralDiag_commutes_proj A f k,← map_add]
  congr 1
  have he := congrArg (fun Y:EndOp E => Y (x:E))
    (show spectralDiag A f*opComm (spectralDiag A f) X+
      opComm (spectralDiag A f) X*spectralDiag A f=
      opComm (spectralDiag A (fun z => f z*f z)) X by
        rw [← spectralDiag_mul]; unfold opComm; noncomm_ring)
  simpa only [LinearMap.add_apply,mul_apply_eq_comp] using he

theorem bandDiag_comm_bound_of_residual (A X:EndOp E) (f:ℝ→ℝ) (k j p q M:ℝ)
    (hpq:0<p+q) (hM:0≤M)
    (hp:∀ z, k^2≤z → z<(k+1)^2 → p≤f z)
    (hq:∀ z, j^2≤z → z<(j+1)^2 → q≤f z)
    (hres : ∀ x:gramBand A j,
      ‖bandBlock A k j (opComm (spectralDiag A (fun z => f z*f z)) X) x‖≤M*‖x‖)
    (x:gramBand A j) : ‖bandBlock A k j (opComm (spectralDiag A f) X) x‖≤M/(p+q)*‖x‖ := by
  classical
  by_cases hs:Subsingleton (gramBand A j)
  · letI := hs
    rw [Subsingleton.elim x 0,LinearMap.map_zero]; simp
  · letI : Nontrivial (gramBand A j) := not_subsingleton_iff_nontrivial.mp hs
    have hl (y:gramBand A k) : p*‖y‖^2≤(Inner.inner ℂ y (bandDiag A f k y)).re :=
      spectralDiag_band_quad_lower A f k p hp y y.property
    have hr (y:gramBand A j) : q*‖y‖^2≤(Inner.inner ℂ y (bandDiag A f j y)).re :=
      spectralDiag_band_quad_lower A f j q hq y y.property
    exact sum_sylvester_bound (bandDiag A f k) (bandDiag A f j)
      (bandBlock A k j (opComm (spectralDiag A f) X)) p q M hpq hM hl hr
      (fun y => by rw [bandDiag_comm_sum]; exact hres y) x

end
end YangEvenCuts
