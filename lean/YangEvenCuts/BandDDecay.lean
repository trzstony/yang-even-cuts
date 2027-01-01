import YangEvenCuts.BandDCommutator

/-! Bounds for every [D,T] block. Far blocks use the already verified
exponential decay of the T block after subtracting the band center.
Nearby blocks use the positive Sylvester sum inverse. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem alLetter_band_norm (A:EndOp E) (j:ℝ) (hj:1≤j)
    (hJ: ∀ y:E, ‖alJ A y‖≤‖y‖) (u:Bool) (x:E) (hx:x∈gramBand A j) :
    ‖alLetter A u x‖≤(j+1)*‖x‖ := by
  have h := alLetter_quadratic A hJ u x
  have hh := h.trans (gramBand_quadratic A j x hx).2
  rw [← mul_pow] at hh
  exact le_of_sq_le_sq hh (by positivity)

theorem alJ_symm (A:EndOp E) : star (alJ A)=alJ A := by
  simp [alJ,opComm,star_sub,star_mul]

set_option maxRecDepth 2048 in
theorem N_comm_lower_block (A:EndOp E) (k j:ℝ) (hj:1≤j)
    (hJ:∀ x:E, ‖alJ A x‖≤‖x‖) (x:gramBand A j) :
    ‖bandBlock A k j (opComm (alN A) (alLetter A false)) x‖≤(j+1)*‖x‖ := by
  rw [alN_letter]
  change ‖bandProj A k (-(alJ A (A (x:E))))‖≤(j+1)*‖(x:E)‖
  refine (bandProj_contract A k _).trans ?_
  rw [norm_neg]
  exact (hJ _).trans (alLetter_band_norm A j hj hJ false x x.property)

set_option maxRecDepth 2048 in
theorem N_comm_upper_block (A:EndOp E) (k j:ℝ) (hk:1≤k)
    (hJ:∀ x:E, ‖alJ A x‖≤‖x‖) (x:gramBand A j) :
    ‖bandBlock A k j (opComm (alN A) (alLetter A true)) x‖≤(k+1)*‖x‖ := by
  apply adjoint_bound_transfer (bandBlock A k j (opComm (alN A) (alLetter A true))) _ (by linarith)
  intro y
  rw [bandBlock_adjoint]
  have h : star (opComm (alN A) (alLetter A true)) = -(opComm (alN A) (alLetter A false)) := by
    unfold alN alLetter opComm
    simp [star_sub,star_mul,star_star,neg_sub]
  rw [h]
  change ‖bandProj A j (-(opComm (alN A) (alLetter A false) (y:E)))‖≤(k+1)*‖(y:E)‖
  rw [map_neg,norm_neg]
  exact N_comm_lower_block A j k hk hJ y

theorem bandD_comm_uniform (A:EndOp E) (k j:ℝ) (hk:1≤k) (hj:1≤j)
    (hJ:∀ x:E, ‖alJ A x‖≤‖x‖) (u:Bool) (x:gramBand A j) :
    ‖bandBlock A k j (opComm (gramD A) (alLetter A u)) x‖≤‖x‖ := by
  cases u
  · have h := bandD_comm_bound_of_residual A (alLetter A false) k j hk hj (j+1)
      (by linarith) (N_comm_lower_block A k j hj hJ) x
    exact h.trans (by
      have hh : (j+1)/(k+j)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_right hh (norm_nonneg x))
  · have h := bandD_comm_bound_of_residual A (alLetter A true) k j hk hj (k+1)
      (by linarith) (N_comm_upper_block A k j hk hJ) x
    exact h.trans (by
      have hh : (k+1)/(k+j)≤1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_right hh (norm_nonneg x))

theorem gramD_centered_norm (A:EndOp E) (k c:ℝ) (hk:1≤k) (x:E) (hx:x∈gramBand A k) :
    ‖gramD A x-(c:ℂ) • x‖≤(|k-c|+1)*‖x‖ := by
  have hh : ‖gramD A x-(c:ℂ) • x‖^2≤((|k-c|+1)*‖x‖)^2 := by
    rw [← (gramBasis A).repr.norm_map (gramD A x-(c:ℂ) • x),
      ← (gramBasis A).repr.norm_map x,EuclideanSpace.norm_sq_eq,mul_pow,
      EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,gramD,spectralDiag_repr,← sub_mul,← Complex.ofReal_sub,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    by_cases hi : k^2≤gramEigenvalues A i+1 ∧ gramEigenvalues A i+1<(k+1)^2
    · have h1 := Real.sqrt_le_sqrt hi.1
      have h2 := Real.sqrt_le_sqrt hi.2.le
      rw [Real.sqrt_sq (by linarith : 0≤k)] at h1
      rw [Real.sqrt_sq (by linarith : 0≤k+1)] at h2
      have habs : |Real.sqrt (gramEigenvalues A i+1)-c|≤|k-c|+1 := by
        have hh := abs_sub_le (Real.sqrt (gramEigenvalues A i+1)) k c
        rw [show |Real.sqrt (gramEigenvalues A i+1)-k|=
          Real.sqrt (gramEigenvalues A i+1)-k from abs_of_nonneg (by linarith)] at hh
        linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
    · rw [hx i hi,norm_zero]; simp
  exact le_of_sq_le_sq hh (by positivity)

theorem bandD_comm_from_block (A X:EndOp E) (k j:ℝ) (hk:1≤k) (hj:1≤j)
    (C:ℝ) (hC:0≤C) (hX:∀ x:gramBand A j, ‖bandBlock A k j X x‖≤C*‖x‖)
    (x:gramBand A j) :
    ‖bandBlock A k j (opComm (gramD A) X) x‖≤(|k-j|+2)*C*‖x‖ := by
  let Xb := bandBlock A k j X
  let y : gramBand A j := bandD A j x-(j:ℂ) • x
  let z : gramBand A k := bandD A k (Xb x)-(j:ℂ) • Xb x
  have hy : ‖y‖≤‖x‖ := by
    change ‖gramD A (x:E)-(j:ℂ) • (x:E)‖≤‖(x:E)‖
    simpa using gramD_centered_norm A j j hj x x.property
  have hz : ‖z‖≤(|k-j|+1)*‖Xb x‖ := by
    exact gramD_centered_norm A k j hk (Xb x) (Xb x).property
  have he : bandBlock A k j (opComm (gramD A) X) x=z-Xb y := by
    apply Subtype.ext
    simp only [z,y,Xb,Submodule.coe_sub,Submodule.coe_smul,bandD_apply,bandBlock_apply,opComm,
      LinearMap.sub_apply,mul_apply_eq_comp,map_sub,map_smul]
    have hproj (w:E) := (spectralDiag_commutes_proj A Real.sqrt k w)
    rw [← show bandProj A k (gramD A (X x))=gramD A (bandProj A k (X x)) from hproj _]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h1 := hz.trans (mul_le_mul_of_nonneg_left (hX x) (by positivity : 0≤|k-j|+1))
  have h2 := (hX y).trans (mul_le_mul_of_nonneg_left hy hC)
  exact (add_le_add h1 h2).trans (by ring_nf; exact le_rfl)

#print axioms bandD_comm_from_block
#print axioms bandD_comm_uniform
end
end YangEvenCuts
