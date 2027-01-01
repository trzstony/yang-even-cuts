import YangEvenCuts.PairGramOperator

/-! Verify the precise physical pair matrix convention: its row I,
column J is the inner product with the J contraction in the bra.
The linear Gram in conjugated coordinates has the conjugate entries. -/
namespace YangEvenCuts
open scoped InnerProductSpace Matrix
section
variable {n:ℕ}
local notation "P" => HilbertForm (2*n) 2
local notation "I" => DetIndex (2*n) 2

noncomputable def pairCovMatrix (R:ℝ) (x:PlaneFock n) : Matrix I I ℂ :=
  fun i j => Inner.inner ℂ (normalizedLower R (detBasis j) x) (normalizedLower R (detBasis i) x)

theorem conjugatePair_single (i:I) :
    conjugatePair (EuclideanSpace.single i (1:ℂ))=detBasis i := by
  funext j
  simp only [conjugatePair,PiLp.single_apply,detBasis]
  by_cases h:j=i
  · subst j; simp
  · simp [h,Ne.symm h]

theorem pairGram_entry (R:ℝ) (x:PlaneFock n) (i j:I) :
    (pairGram R x (EuclideanSpace.single j (1:ℂ))) i=star (pairCovMatrix R x i j) := by
  have h := pairGram_inner R x (EuclideanSpace.single i (1:ℂ)) (EuclideanSpace.single j (1:ℂ))
  simp only [EuclideanSpace.inner_single_left,map_one,one_mul] at h
  -- In the complex case conjugation of 1 equals 1.
  change (pairGram R x (EuclideanSpace.single j (1:ℂ))) i =
    Inner.inner ℂ (normalizedLower R (conjugatePair (EuclideanSpace.single i 1)) x)
      (normalizedLower R (conjugatePair (EuclideanSpace.single j 1)) x) at h
  rw [conjugatePair_single,conjugatePair_single] at h
  rw [h,pairCovMatrix,← inner_conj_symm]
  rfl

end
end YangEvenCuts
