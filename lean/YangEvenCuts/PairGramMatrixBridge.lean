import YangEvenCuts.PairGramCoordinates
import Mathlib.Analysis.Normed.Lp.Matrix

namespace YangEvenCuts
open scoped InnerProductSpace Matrix
section
variable {n:ℕ}
local notation "P" => HilbertForm (2*n) 2
local notation "I" => DetIndex (2*n) 2

noncomputable def conjugatePairVector (w:P) : P := WithLp.toLp 2 (conjugatePair w)

theorem conjugatePairVector_involutive : Function.Involutive (conjugatePairVector (n:=n)) := by
  intro v
  ext i
  exact star_star (v i)

theorem conjugatePairVector_inner (v w:P) :
    Inner.inner ℂ (conjugatePairVector v) (conjugatePairVector w)=star (Inner.inner ℂ v w) := by
  simp only [PiLp.inner_apply,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (w i) * star (star (v i))=star (w i*star (v i))
  rw [star_mul]
  ring

theorem pairGram_matrix_eq (R:ℝ) (x:PlaneFock n) :
    Matrix.toEuclideanLin ((pairCovMatrix R x).map star)=pairGram R x := by
  apply (EuclideanSpace.basisFun I ℂ).toBasis.ext
  intro j
  rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  ext i
  rw [Matrix.toLpLin_apply]
  change (((pairCovMatrix R x).map star)*ᵥ WithLp.ofLp (EuclideanSpace.single j 1)) i =
    (pairGram R x (EuclideanSpace.single j 1)) i
  rw [pairGram_entry]
  simp [Matrix.mulVec,dotProduct,PiLp.single_apply,Matrix.map_apply]

theorem pairCovMatrix_conjugate_action (R:ℝ) (x:PlaneFock n) (v:P) :
    Matrix.toEuclideanLin (pairCovMatrix R x) (conjugatePairVector v)=
      conjugatePairVector (pairGram R x v) := by
  rw [← pairGram_matrix_eq]
  ext i
  simp only [Matrix.toLpLin_apply,conjugatePairVector,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,
    Matrix.map_apply,conjugatePair,star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul,star_star,mul_comm]

end
end YangEvenCuts
