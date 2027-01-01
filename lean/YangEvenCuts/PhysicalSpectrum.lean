import YangEvenCuts.PhysicalDetBridge
import YangEvenCuts.DensitySpectrum

/-! The physical reduced density and determinant-coordinate reduced density
have identical nonzero eigenvalues; absence of additional support is not
merely a trace identity. -/
namespace YangEvenCuts
open scoped BigOperators ComplexOrder Matrix

noncomputable def exteriorEmbeddingMatrix (d k : ℕ) :
    Matrix (TensorIndex d k) (DetIndex d k) ℂ :=
  fun T I => antiBasis I T

theorem embeddingMatrix_isometry (d k : ℕ) :
    (exteriorEmbeddingMatrix d k)ᴴ * exteriorEmbeddingMatrix d k = 1 := by
  ext I J
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,exteriorEmbeddingMatrix,Matrix.one_apply]
  exact antiBasis_inner I J

theorem tensorDensity_matrix {d k : ℕ}
    (ρ : Matrix (DetIndex d k) (DetIndex d k) ℂ) :
    tensorDensity ρ = exteriorEmbeddingMatrix d k * ρ * (exteriorEmbeddingMatrix d k)ᴴ := by
  ext T U
  simp only [tensorDensity,exteriorEmbeddingMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

theorem exteriorEmbedding_mulVec {d k : ℕ} (ψ : Form d k) :
    (exteriorEmbeddingMatrix d k).mulVec ψ = antiEmbed ψ := by
  funext T
  simp only [Matrix.mulVec,dotProduct,exteriorEmbeddingMatrix,antiEmbed,mul_comm]

theorem exteriorEmbedding_injective {d k : ℕ} :
    Function.Injective ((exteriorEmbeddingMatrix d k).mulVec) := by
  intro x y h
  have he := congrArg ((exteriorEmbeddingMatrix d k)ᴴ.mulVec) h
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,embeddingMatrix_isometry,
    Matrix.one_mulVec,Matrix.one_mulVec] at he

/-- Nonzero eigenvalues agree exactly for every matrix, irrespective of
positivity. The proof constructs eigenvectors in both directions. -/
theorem tensorDensity_nonzero_eigenvalue_iff {d k : ℕ}
    (ρ : Matrix (DetIndex d k) (DetIndex d k) ℂ) (z : ℂ) (hz : z ≠ 0) :
    (∃ x : TensorVec d k, x ≠ 0 ∧ (tensorDensity ρ).mulVec x = z • x) ↔
    (∃ x : Form d k, x ≠ 0 ∧ ρ.mulVec x = z • x) := by
  let E := exteriorEmbeddingMatrix d k
  have hE : Eᴴ * E = 1 := embeddingMatrix_isometry d k
  rw [tensorDensity_matrix]
  change (∃ x : TensorVec d k, x ≠ 0 ∧ (E*ρ*Eᴴ).mulVec x = z • x) ↔ _
  constructor
  · rintro ⟨x,hx,he⟩
    let y := Eᴴ.mulVec x
    have he' : E.mulVec (ρ.mulVec y) = z • x := by
      simpa [← Matrix.mulVec_mulVec,y,Matrix.mul_assoc] using he
    have hne : y ≠ 0 := by
      intro h
      rw [h,Matrix.mulVec_zero,Matrix.mulVec_zero] at he'
      exact hx ((smul_eq_zero.mp he'.symm).resolve_left hz)
    refine ⟨y,hne,?_⟩
    have h := congrArg (fun v => Eᴴ.mulVec v) he'
    change Eᴴ.mulVec (E.mulVec (ρ.mulVec y)) = Eᴴ.mulVec (z • x) at h
    rw [Matrix.mulVec_mulVec,hE,Matrix.one_mulVec,Matrix.mulVec_smul] at h
    exact h
  · rintro ⟨x,hx,he⟩
    let y := E.mulVec x
    have hy : y ≠ 0 := by
      intro h
      have h' : E.mulVec x = E.mulVec 0 := by simpa [y] using h
      exact hx (exteriorEmbedding_injective h')
    refine ⟨y,hy,?_⟩
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have h : Eᴴ.mulVec y = x := by
      simp [y,Matrix.mulVec_mulVec,hE]
    rw [h,he,Matrix.mulVec_smul]

theorem physicalCut_nonzero_eigenvalue_iff {d k l : ℕ}
    (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (z : ℂ) (hz : z ≠ 0) :
    (∃ x : TensorVec d k, x ≠ 0 ∧ (physicalCut ρ).mulVec x = z • x) ↔
      (∃ x : Form d k, x ≠ 0 ∧ (mixedCutRDM ρ).mulVec x = z • x) := by
  rw [physicalCut_bridge ρ hp ht]
  exact tensorDensity_nonzero_eigenvalue_iff _ z hz

#print axioms physicalCut_nonzero_eigenvalue_iff
end YangEvenCuts
