import YangEvenCuts.BandProjection

/-! Explicit finite-dimensional positive square root D=(A†A+1)^(1/2)
in the true Gram eigenbasis. All spectral estimates are coordinate
equalities rather than assumed functional calculus laws. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 300000 in
theorem gramEigenvalues_nonneg (A:EndOp E) (i:Fin (Module.finrank ℂ E)) : 0≤gramEigenvalues A i := by
  let v := gramBasis A i
  have hv : ‖v‖=1 := (gramBasis A).orthonormal.norm_eq_one i
  have he : alN A v=(gramEigenvalues A i:ℂ) • v :=
    (LinearMap.isSymmetric_adjoint_mul_self A).apply_eigenvectorBasis rfl i
  have hi : (Inner.inner ℂ v (alN A v)).re = ‖A v‖^2 := by
    rw [alN,mul_apply_eq_comp,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have hnorm : Inner.inner ℂ v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K,hv]
    norm_num
  rw [he,inner_smul_right,hnorm,mul_one,Complex.ofReal_re] at hi
  rw [hi]
  positivity

noncomputable def spectralDiag (A:EndOp E) (f:ℝ→ℝ) : EndOp E := by
  let B := gramBasis A
  refine {
    toFun := fun x => B.repr.symm (WithLp.toLp 2 fun i => (f (gramEigenvalues A i+1):ℂ)*(B.repr x i))
    map_add' := ?_
    map_smul' := ?_
  }
  · intro x y
    rw [← map_add]
    congr 1
    ext i
    simp only [WithLp.ofLp_toLp,PiLp.add_apply,map_add]
    ring
  · intro c x
    rw [← map_smul]
    congr 1
    ext i
    simp only [WithLp.ofLp_toLp,PiLp.smul_apply,map_smul,RingHom.id_apply,smul_eq_mul]
    ring

theorem spectralDiag_repr (A:EndOp E) (f:ℝ→ℝ) (x:E) (i:Fin (Module.finrank ℂ E)) :
    (gramBasis A).repr (spectralDiag A f x) i =
      (f (gramEigenvalues A i+1):ℂ)*(gramBasis A).repr x i := by simp [spectralDiag]

noncomputable def gramD (A:EndOp E) : EndOp E := spectralDiag A Real.sqrt

theorem gramD_sq (A:EndOp E) : gramD A * gramD A=alN A+1 := by
  ext x
  apply (gramBasis A).repr.injective
  ext i
  rw [mul_apply_eq_comp,gramD,spectralDiag_repr,spectralDiag_repr,gramBasis_diag,← mul_assoc]
  have he : (Real.sqrt (gramEigenvalues A i+1):ℂ)*(Real.sqrt (gramEigenvalues A i+1):ℂ) =
      ((gramEigenvalues A i+1 : ℝ):ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith [gramEigenvalues_nonneg A i] :
      0≤gramEigenvalues A i+1)
  rw [he]

theorem spectralDiag_inner (A:EndOp E) (f:ℝ→ℝ) (x y:E) :
    Inner.inner ℂ (spectralDiag A f x) y=Inner.inner ℂ x (spectralDiag A f y) := by
  rw [← (gramBasis A).repr.inner_map_map (spectralDiag A f x) y,
      ← (gramBasis A).repr.inner_map_map x (spectralDiag A f y),
      PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [spectralDiag_repr,spectralDiag_repr]
  simp [RCLike.inner_apply,Complex.star_def,map_mul]
  ring

theorem spectralDiag_quadratic (A:EndOp E) (f:ℝ→ℝ) (x:E) :
    (Inner.inner ℂ x (spectralDiag A f x)).re =
      ∑ i, f (gramEigenvalues A i+1)*‖(gramBasis A).repr x i‖^2 := by
  rw [← (gramBasis A).repr.inner_map_map x (spectralDiag A f x),PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [spectralDiag_repr]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  let c := (gramBasis A).repr x i
  rw [show (f (gramEigenvalues A i+1):ℂ)*c*star c =
    (f (gramEigenvalues A i+1):ℂ)*(c*star c) by ring]
  simp [c,Complex.star_def,Complex.mul_conj',pow_two,Complex.mul_re]

theorem spectralDiag_commutes_proj (A:EndOp E) (f:ℝ→ℝ) (j:ℝ) (x:E) :
    bandProj A j (spectralDiag A f x)=spectralDiag A f (bandProj A j x) := by
  classical
  apply (gramBasis A).repr.injective
  ext i
  rw [bandProj_repr,spectralDiag_repr,spectralDiag_repr,bandProj_repr]
  split_ifs <;> simp

theorem gramD_band_quadratic (A:EndOp E) (j:ℝ) (hj:1≤j) (x:E) (hx:x∈gramBand A j) :
    j*‖x‖^2 ≤ (Inner.inner ℂ x (gramD A x)).re ∧
    (Inner.inner ℂ x (gramD A x)).re ≤ (j+1)*‖x‖^2 := by
  rw [gramD,spectralDiag_quadratic,← (gramBasis A).repr.norm_map x,EuclideanSpace.norm_sq_eq,
    Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · by_cases hi : j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
    · have h := Real.sqrt_le_sqrt hi.1
      rw [Real.sqrt_sq (by linarith : 0≤j)] at h
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    · rw [hx i hi,norm_zero]; simp
  · by_cases hi : j^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(j+1)^2
    · have h := Real.sqrt_le_sqrt hi.2.le
      rw [Real.sqrt_sq (by linarith : 0≤j+1)] at h
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    · rw [hx i hi,norm_zero]; simp

#print axioms gramD_sq
#print axioms gramD_band_quadratic
end
end YangEvenCuts
