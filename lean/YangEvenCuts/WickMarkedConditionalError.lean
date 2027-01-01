import YangEvenCuts.WickIndependentExpectation

namespace YangEvenCuts
open scoped BigOperators
section
variable {κ ι:Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Condition on the one or two touched sampling positions. The remaining
sample law is unchanged, and an expansion of total absolute coefficient
weight ε contributes at most εC if every residual expectation is bounded
by C. -/
theorem wickConditional_weighted_error (p:κ→Prop) [DecidablePred p]
    (g:ι→ℝ) (hg:∀ i,0≤g i) (hs:∑ i,g i=1)
    (F G:(κ→ι)→ℂ) (ε C:ℝ) (hε:0≤ε) (hC:0≤C)
    {η:Type*} (S:Finset η)
    (c:({i:κ // p i}→ι)→η→ℂ)
    (H:({i:κ // p i}→ι)→η→({i:κ // ¬p i}→ι)→ℂ)
    (hexpand:∀ x y,F (wickConditionalJoin p x y)-G (wickConditionalJoin p x y)=
      ∑ i∈S,c x i*H x i y)
    (hweight:∀ x,∑ i∈S,‖c x i‖≤ε)
    (hbound:∀ x i,i∈S→‖wickIndependentExpect g (H x i)‖≤C) :
    ‖wickIndependentExpect g F-wickIndependentExpect g G‖≤ε*C := by
  rw [←wickIndependentExpect_sub]
  apply wickConditional_bound p g hg hs
  intro x
  have he:(fun y=>F (wickConditionalJoin p x y)-G (wickConditionalJoin p x y))=
      fun y=>∑ i∈S,c x i*H x i y:=funext (hexpand x)
  rw [he,wickIndependentExpect_sum]
  simp_rw [wickIndependentExpect_mul_const]
  calc
    _ ≤ ∑ i∈S,‖c x i*wickIndependentExpect g (H x i)‖:=norm_sum_le _ _
    _ ≤ ∑ i∈S,‖c x i‖*C:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound x i hi) (norm_nonneg _)
    _ ≤ _:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hweight x) hC

end
end YangEvenCuts
