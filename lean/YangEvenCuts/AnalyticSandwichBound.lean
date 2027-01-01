import YangEvenCuts.ComplexSpectralSandwich
import YangEvenCuts.ConcentrationStrip

/-! Transfer real-exponential conjugation bounds to complex strips
by unitary diagonal phases, then use scalar matrix elements. -/
namespace YangEvenCuts
open scoped BigOperators Matrix InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem sandwich_imaginary_split (M:Matrix ι ι ℂ) (d:ι→ℝ) (z:ℂ) :
    complexSandwich M d z=
      complexDiagonalExp d ((z.im:ℂ)*Complex.I)*complexSandwich M d (z.re:ℂ)*
        complexDiagonalExp d ((-z.im:ℝ)*Complex.I) := by
  ext i j
  simp only [complexDiagonalExp,Matrix.diagonal_mul,Matrix.mul_diagonal,complexSandwich,Complex.ofReal_sub]
  have hz : z=(z.re:ℂ)+(z.im:ℂ)*Complex.I := (Complex.re_add_im z).symm
  have he : z*((d i:ℂ)-(d j:ℂ))=
      ((z.im:ℂ)*Complex.I)*(d i:ℂ)+(z.re:ℂ)*((d i:ℂ)-(d j:ℂ))+((-z.im:ℝ):ℂ)*Complex.I*(d j:ℂ) := by
    nth_rw 1 [hz]
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_add]
  ring

theorem sandwich_bound_from_real (M:Matrix ι ι ℂ) (d:ι→ℝ) (a C:ℝ)
    (h:∀ r:ℝ, |r|≤a → ∀ x:EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanLin (complexSandwich M d r) x‖≤C*‖x‖)
    (z:ℂ) (hz:|z.re|≤a) (x:EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin (complexSandwich M d z) x‖≤C*‖x‖ := by
  rw [sandwich_imaginary_split,Matrix.toLpLin_mul_same,Matrix.toLpLin_mul_same]
  simp only [LinearMap.comp_apply,complexDiagonal_imag_norm]
  have hh := h z.re hz (Matrix.toEuclideanLin (complexDiagonalExp d ((-z.im:ℝ)*Complex.I)) x)
  rwa [complexDiagonal_imag_norm] at hh

/-- Exact scalar matrix-element perturbation of the conjugated
operator on the narrow analytic disc. -/
theorem sandwich_matrix_element_perturb (M:Matrix ι ι ℂ) (d:ι→ℝ) (a C:ℝ)
    (ha:0<a) (hC:1≤C)
    (h:∀ r:ℝ, |r|≤a → ∀ x:EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanLin (complexSandwich M d r) x‖≤C*‖x‖)
    (h0:∀ x:EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin M x‖≤‖x‖)
    (u v:EuclideanSpace ℂ ι) (hu:‖u‖=1) (hv:‖v‖=1)
    (z:ℂ) (hz:‖z‖≤narrowRadius a C/(16*Real.exp 1)) :
    ‖Inner.inner ℂ u (Matrix.toEuclideanLin (complexSandwich M d z) v)-
       Inner.inner ℂ u (Matrix.toEuclideanLin M v)‖≤1/8 := by
  let f := sandwichScalar M d u v
  have hb (z:ℂ) (hz:|z.re|≤a) : ‖f z‖≤C := by
    change ‖sandwichScalar M d u v z‖≤C
    rw [sandwichScalar_inner]
    have hh := sandwich_bound_from_real M d a C h z hz v
    rw [hv,mul_one] at hh
    simpa [hu] using (norm_inner_le_norm (𝕜:=ℂ) u (Matrix.toEuclideanLin (complexSandwich M d z) v)).trans
      (mul_le_mul_of_nonneg_left hh (norm_nonneg u))
  have hz0 (z:ℂ) (hz':z.re=0) : ‖f z‖≤1 := by
    change ‖sandwichScalar M d u v z‖≤1
    rw [sandwichScalar_inner]
    rw [sandwich_imaginary_split, hz',Complex.ofReal_zero,complexSandwich_zero,Matrix.toLpLin_mul_same,Matrix.toLpLin_mul_same]
    simp only [LinearMap.comp_apply]
    have hh := norm_inner_le_norm (𝕜:=ℂ) u (Matrix.toEuclideanLin (complexDiagonalExp d ((z.im:ℂ)*Complex.I))
      (Matrix.toEuclideanLin M (Matrix.toEuclideanLin (complexDiagonalExp d ((-z.im:ℝ)*Complex.I)) v)))
    rw [hu,one_mul,complexDiagonal_imag_norm] at hh
    have hh' := h0 (Matrix.toEuclideanLin (complexDiagonalExp d ((-z.im:ℝ)*Complex.I)) v)
    rw [complexDiagonal_imag_norm,hv] at hh'
    exact hh.trans hh'
  have hh := narrow_disk_perturbation f a C ha hC (sandwichScalar_differentiable M d u v) hb hz0 z hz
  change ‖sandwichScalar M d u v z-sandwichScalar M d u v 0‖≤_ at hh
  rw [sandwichScalar_inner,sandwichScalar_inner,complexSandwich_zero] at hh
  exact hh


theorem sandwich_operator_perturb (M:Matrix ι ι ℂ) (d:ι→ℝ) (a C:ℝ)
    (ha:0<a) (hC:1≤C)
    (h:∀ r:ℝ, |r|≤a → ∀ x:EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanLin (complexSandwich M d r) x‖≤C*‖x‖)
    (h0:∀ x:EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin M x‖≤‖x‖)
    (z:ℂ) (hz:‖z‖≤narrowRadius a C/(16*Real.exp 1))
    (x:EuclideanSpace ℂ ι) :
    ‖(Matrix.toEuclideanLin (complexSandwich M d z)-Matrix.toEuclideanLin M) x‖≤‖x‖/8 := by
  let T := Matrix.toEuclideanLin (complexSandwich M d z)-Matrix.toEuclideanLin M
  have hunit (v:EuclideanSpace ℂ ι) (hv:‖v‖=1) : ‖T v‖≤1/8 := by
    by_cases hT:T v=0
    · rw [hT,norm_zero]; norm_num
    let u := ((‖T v‖⁻¹:ℝ):ℂ) • T v
    have hpos := norm_pos_iff.mpr hT
    have hu:‖u‖=1 := by
      dsimp [u]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne']
    have hh := sandwich_matrix_element_perturb M d a C ha hC h h0 u v hu hv z hz
    rw [← inner_sub_right] at hh
    change ‖Inner.inner ℂ u (T v)‖≤1/8 at hh
    have he : Inner.inner ℂ u (T v)=(‖T v‖:ℂ) := by
      change Inner.inner ℂ (((‖T v‖⁻¹:ℝ):ℂ) • T v) (T v)=_
      rw [inner_smul_left,inner_self_eq_norm_sq_to_K,Complex.conj_ofReal]
      have hn : (‖T v‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [Complex.ofReal_inv]
      field_simp [hn] <;> push_cast <;> rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
    exact hh
  by_cases hx:x=0
  · subst x; simp [T]
  let v := ((‖x‖⁻¹:ℝ):ℂ) • x
  have hx0 := norm_pos_iff.mpr hx
  have hv:‖v‖=1 := by
    dsimp [v]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx0.le),inv_mul_cancel₀ hx0.ne']
  have hve : ((‖x‖:ℝ):ℂ) • v=x := by
    dsimp [v]; rw [smul_smul,mul_inv_cancel₀ hx0.ne',one_smul]
  have hnorm := hunit v hv
  change ‖T x‖≤‖x‖/8
  calc
    _ = ‖T (((‖x‖:ℝ):ℂ) • v)‖ := by rw [hve]
    _ = ‖x‖*‖T v‖ := by rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖x‖*(1/8) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = _ := by ring


end
end YangEvenCuts
