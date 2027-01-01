import YangEvenCuts.WickPositiveFamilyScale
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E F G:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
variable {ι κ:Type*} [Fintype ι] [Fintype κ]

/-- Squared Hilbert–Schmidt norm is independent of the orthonormal basis. -/
theorem wickHS_basis_invariant (A:E→ₗ[ℂ] F) (e:OrthonormalBasis ι ℂ E) (f:OrthonormalBasis κ ℂ F) :
    (∑ i,‖A (e i)‖^2)=∑ j,‖A.adjoint (f j)‖^2 := by
  classical
  calc
    _ = ∑ i,∑ j,‖Inner.inner ℂ (f j) (A (e i))‖^2:=by simp_rw [f.sum_sq_norm_inner_right]
    _ = ∑ j,∑ i,‖Inner.inner ℂ (A.adjoint (f j)) (e i)‖^2:=by
      rw [Finset.sum_comm]
      simp_rw [LinearMap.adjoint_inner_left]
    _ = _:=by simp_rw [e.sum_sq_norm_inner_left]

theorem wickHS_basis_change {ι':Type*} [Fintype ι'] (A:E→ₗ[ℂ] F) (e:OrthonormalBasis ι ℂ E) (e':OrthonormalBasis ι' ℂ E) :
    (∑ i,‖A (e i)‖^2)=∑ i,‖A (e' i)‖^2 := by
  classical
  let f:=stdOrthonormalBasis ℂ F
  rw [wickHS_basis_invariant A e f,wickHS_basis_invariant A e' f]

theorem wickGram_left_symmetric (D:E→ₗ[ℂ] F) : (D.comp D.adjoint).IsSymmetric:=by
  have h:=LinearMap.isSymmetric_adjoint_comp_self D.adjoint
  rwa [LinearMap.adjoint_adjoint] at h

theorem wickGram_left_quad (D:E→ₗ[ℂ] F) (y:F) :
    (Inner.inner ℂ y ((D.comp D.adjoint) y)).re=‖D.adjoint y‖^2:=by
  change (Inner.inner ℂ y (D (D.adjoint y))).re=_
  rw [←LinearMap.adjoint_inner_left]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem wickGram_left_eig_nonneg (D:E→ₗ[ℂ] F) {i:Fin (Module.finrank ℂ F)} :
    0≤(wickGram_left_symmetric D).eigenvalues rfl i:=by
  let h:=wickGram_left_symmetric D
  let b:=h.eigenvectorBasis rfl
  let lam:=h.eigenvalues rfl
  have hq:=wickGram_left_quad D (b i)
  rw [h.apply_eigenvectorBasis rfl i,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one] at hq
  simp at hq
  change 0≤lam i
  linarith [sq_nonneg ‖D.adjoint (b i)‖]

theorem wickGram_left_eig_bound (D:E→ₗ[ℂ] F) (M:ℝ) (hM:0≤M)
    (hD:∀ x:E,‖D x‖≤M*‖x‖) (i:Fin (Module.finrank ℂ F)) :
    (wickGram_left_symmetric D).eigenvalues rfl i≤M^2:=by
  let h:=wickGram_left_symmetric D
  let b:=h.eigenvectorBasis rfl
  let lam:=h.eigenvalues rfl
  let y:=b i
  let x:=D.adjoint y
  have hy:‖y‖=1:=b.orthonormal.norm_eq_one i
  have he:D x=(lam i:ℂ) • y:=h.apply_eigenvectorBasis rfl i
  have hq:=wickGram_left_quad D y
  change (Inner.inner ℂ y (D x)).re=‖x‖^2 at hq
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hy] at hq
  simp at hq
  have hd:=hD x
  rw [he,norm_smul,hy,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wickGram_left_eig_nonneg D)] at hd
  have hnorm:‖x‖≤M:=by
    by_cases hz:‖x‖=0
    · rw [hz]; exact hM
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
      nlinarith only [hd,hq]
  change lam i≤M^2
  exact hq.trans_le (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

theorem wickGram_left_trace (D:E→ₗ[ℂ] F) (e:OrthonormalBasis ι ℂ E) :
    (∑ i,(wickGram_left_symmetric D).eigenvalues rfl i)=∑ i,‖D (e i)‖^2 := by
  let h:=wickGram_left_symmetric D
  let b:=h.eigenvectorBasis rfl
  rw [wickHS_basis_invariant D e b]
  apply Finset.sum_congr rfl
  intro i _
  have hq:=wickGram_left_quad D (b i)
  rw [h.apply_eigenvectorBasis rfl i,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one] at hq
  simpa using hq

theorem wickGram_left_spectral_quad (D:E→ₗ[ℂ] F) (y:F) :
    ‖D.adjoint y‖^2=∑ i,(wickGram_left_symmetric D).eigenvalues rfl i*
      ‖Inner.inner ℂ ((wickGram_left_symmetric D).eigenvectorBasis rfl i) y‖^2 := by
  let h:=wickGram_left_symmetric D
  let b:=h.eigenvectorBasis rfl
  let lam:=h.eigenvalues rfl
  rw [←wickGram_left_quad D y,←b.repr.inner_map_map,PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.eigenvectorBasis_apply_self_apply rfl]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  change ( ((lam i:ℂ)*b.repr y i)*star (b.repr y i)).re=lam i*‖Inner.inner ℂ (b i) y‖^2
  rw [show ((lam i:ℂ)*b.repr y i)*star (b.repr y i)=(lam i:ℂ)*(b.repr y i*star (b.repr y i)) by ring,Complex.star_def,Complex.mul_conj',Complex.mul_re]
  simp [b.repr_apply_apply]
  left
  simp only [pow_two,Complex.mul_re]
  change ‖Inner.inner ℂ (b i) y‖*‖Inner.inner ℂ (b i) y‖-0*0=_
  ring

/-- Spectral decomposition of a rectangular column family, including
zero eigenvalues. No choice of singular vectors for the zero space is needed. -/
theorem wickGram_left_output (D:E→ₗ[ℂ] F) (W:F→ₗ[ℂ] G) (e:OrthonormalBasis ι ℂ E) :
    (∑ i,‖W (D (e i))‖^2)=∑ i,(wickGram_left_symmetric D).eigenvalues rfl i*
      ‖W ((wickGram_left_symmetric D).eigenvectorBasis rfl i)‖^2 := by
  classical
  let g:=stdOrthonormalBasis ℂ G
  let b:=(wickGram_left_symmetric D).eigenvectorBasis rfl
  let lam:=(wickGram_left_symmetric D).eigenvalues rfl
  have hh:=wickHS_basis_invariant (W.comp D) e g
  change (∑ i,‖W (D (e i))‖^2)=_ at hh
  rw [hh,LinearMap.adjoint_comp]
  simp only [LinearMap.comp_apply]
  simp_rw [wickGram_left_spectral_quad,LinearMap.adjoint_inner_right]
  change (∑ j,∑ i,lam i*‖Inner.inner ℂ (W (b i)) (g j)‖^2)=_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,g.sum_sq_norm_inner_left]
  rfl

end
end YangEvenCuts
