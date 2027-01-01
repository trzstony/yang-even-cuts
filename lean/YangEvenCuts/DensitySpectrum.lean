import YangEvenCuts.MixedDensity
import Mathlib.Analysis.Matrix.Spectrum

/-! The eigenvalue conclusion of the mixed exterior-coordinate reduction.
This bridges Rayleigh bounds to the standard Mathlib Hermitian eigenvalues. -/
namespace YangEvenCuts
open scoped BigOperators ComplexOrder

theorem densityQuad_eigenvector {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ)
    (x : ι → ℂ) (lam : ℝ) (he : ρ.mulVec x = lam • x) :
    densityQuad ρ x = lam * ∑ I, ‖x I‖^2 := by
  have hs (I : ι) : ∑ J, ρ I J * x J = (lam : ℂ) * x I := by
    have h := congrFun he I
    simpa [Matrix.mulVec,dotProduct,Pi.smul_apply,Complex.real_smul] using h
  unfold densityQuad
  have h (I : ι) : (∑ J, star (x I) * ρ I J * x J) =
      star (x I) * ((lam : ℂ) * x I) := by
    rw [← hs I,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [h,Complex.re_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [show star (x I) * ((lam : ℂ) * x I) =
    (lam : ℂ) * (star (x I) * x I) by ring]
  simp [Complex.star_def,Complex.conj_mul',pow_two,Complex.mul_re]

theorem mixedCut_eigenvalues_le {d k l : ℕ} {B : ℝ} (hl : l ≤ d)
    (hB : ∀ x : Form d k, ∀ y : Form d l, IsUnit x → IsUnit y → normSq (wedge x y) ≤ B)
    (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ) (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) (j : DetIndex d k) :
    ((mixedCut_positive_trace (k:=k) (l:=l) ρ hp ht).1.isHermitian.eigenvalues j) ≤ B := by
  let γ : Matrix (DetIndex d k) (DetIndex d k) ℂ := mixedCutRDM ρ
  have hh : γ.IsHermitian := (mixedCut_positive_trace ρ hp ht).1.isHermitian
  let u := hh.eigenvectorBasis j
  let x : Form d k := fun I => u I
  have hu : ‖u‖ = 1 := hh.eigenvectorBasis.orthonormal.norm_eq_one j
  have hx : IsUnit x := by
    unfold IsUnit normSq x
    change (∑ I, ‖u I‖^2) = 1
    rw [← EuclideanSpace.norm_sq_eq,hu,one_pow]
  have he : γ.mulVec x = hh.eigenvalues j • x := hh.mulVec_eigenvectorBasis j
  have h := densityQuad_eigenvector γ x (hh.eigenvalues j) he
  change densityQuad γ x = _ * normSq x at h
  rw [show normSq x = 1 from hx,mul_one] at h
  have hm := mixedCut_bound_of_wedge hl hB ρ hp ht x hx
  change densityQuad γ x ≤ B at hm
  rw [h] at hm
  exact hm

#print axioms mixedCut_eigenvalues_le
end YangEvenCuts
