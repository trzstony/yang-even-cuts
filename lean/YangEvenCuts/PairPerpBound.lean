import YangEvenCuts.PairGramMatrixBridge
import YangEvenCuts.MajoranaPowerJensen

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section General
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem spectral_quad_perp_bound (A:EndOp E) (hA:A.IsSymmetric)
    (i₀:Fin (Module.finrank ℂ E)) (C:ℝ) (x:E)
    (hperp:Inner.inner ℂ (hA.eigenvectorBasis rfl i₀) x=0)
    (hC:∀ i,i≠i₀→hA.eigenvalues rfl i≤C) :
    (Inner.inner ℂ x (A x)).re≤C*‖x‖^2 := by
  let b:=hA.eigenvectorBasis rfl
  have hh:=symmetric_power_quadratic A hA x 1
  simp only [pow_one] at hh
  rw [hh,← b.repr.norm_map x,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi:i=i₀
  · subst i
    have hzero:b.repr x i₀=0:=by rw [b.repr_apply_apply]; exact hperp
    rw [hzero,norm_zero,zero_pow (by decide),mul_zero,mul_zero]
  · exact mul_le_mul_of_nonneg_right (hC i hi) (sq_nonneg _)

end General
section
attribute [local irreducible] pairGram normalizedLower
variable {n:ℕ}
local notation "P" => HilbertForm (2*n) 2
local notation "I" => Fin (Module.finrank ℂ P)

noncomputable def leadingPairForm (R:ℝ) (ξ:PlaneFock n) (i₀:I) : Form (2*n) 2 :=
  conjugatePair ((pairGram_symmetric R ξ).eigenvectorBasis rfl i₀)

theorem leadingPairForm_unit (R:ℝ) (ξ:PlaneFock n) (i₀:I) :
    IsUnit (leadingPairForm R ξ i₀) := by
  unfold IsUnit leadingPairForm
  rw [conjugatePair_norm,(pairGram_symmetric R ξ).eigenvectorBasis rfl |>.orthonormal.norm_eq_one,one_pow]

theorem pairGram_perp_normSq (R:ℝ) (ξ:PlaneFock n) (i₀:I) (C:ℝ)
    (w:Form (2*n) 2) (hw:IsUnit w) (hperp:inner (leadingPairForm R ξ i₀) w=0)
    (hC:∀ i:I,i≠i₀→(pairGram_symmetric R ξ).eigenvalues rfl i≤C) :
    ‖normalizedLower R w ξ‖^2≤C := by
  let b:=(pairGram_symmetric R ξ).eigenvectorBasis rfl
  let v:P:=conjugatePairVector (WithLp.toLp 2 w)
  have hvw:conjugatePair v=w:=by
    funext i
    change star (star (w i))=_
    exact star_star _
  have hV:‖v‖^2=1:=by rw [←conjugatePair_norm,hvw]; exact hw
  have hinner:Inner.inner ℂ (conjugatePairVector (b i₀)) (WithLp.toLp 2 w:P)=0:=by
    rw [PiLp.inner_apply]
    change (∑ i:DetIndex (2*n) 2,w i*star (conjugatePair (b i₀) i))=0
    simpa only [inner,leadingPairForm,b,mul_comm] using hperp
  have hconj:=conjugatePairVector_inner (conjugatePairVector (b i₀)) (WithLp.toLp 2 w:P)
  rw [conjugatePairVector_involutive,hinner,star_zero] at hconj
  have hh:=spectral_quad_perp_bound (pairGram R ξ) (pairGram_symmetric R ξ) i₀ C v hconj hC
  rw [pairGram_quad,hvw,hV,mul_one] at hh
  exact hh

end
end YangEvenCuts
