import YangEvenCuts.WickSortedTargetEval

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {F κ ι:Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable {d:ℕ}
local notation "s" => Fintype.card κ

attribute [local irreducible] wickIndependentExpect wickSortedTarget wickSampleWord wickSymmetricVector wickFixedSubword
set_option maxHeartbeats 1000000 in
theorem wickSortedTarget_average (g:ι→ℝ) (fixed:F→WickOp d) (A:ι→WickOp d)
    (ξ:Reused.Fk (Fin d)) (W:List (WickMarkedToken F κ)) :
    (((Fintype.card κ).factorial:ℂ)⁻¹)^2*
      (∑ e:Equiv.Perm (Fin s),∑ e':Equiv.Perm (Fin s),
        wickIndependentExpect g (fun f:κ→ι=>
          Inner.inner ℂ ξ (((wickSortedTarget W e e').map (wickTokenEval fixed (wickPairOperator A) f)).prod ξ)))=
    wickIndependentExpect g (fun f:Fin s→ι=>
      Inner.inner ℂ (wickSymmetricVector (wickSampleWord A ξ) f)
        (wickFixedSubword fixed W (wickSymmetricVector (wickSampleWord A ξ) f))) := by
  classical
  have he (e e':Equiv.Perm (Fin s)) :
      wickIndependentExpect g (fun f:κ→ι=>Inner.inner ℂ ξ
        (((wickSortedTarget W e e').map (wickTokenEval fixed (wickPairOperator A) f)).prod ξ))=
      wickIndependentExpect g (fun f:Fin s→ι=>Inner.inner ℂ (wickSampleWord A ξ (f∘e))
        (wickFixedSubword fixed W (wickSampleWord A ξ (f∘e')))) := by
    simp_rw [wickSortedTarget_inner]
    exact wickIndependentExpect_reindex g (Fintype.equivFin κ) (fun f:Fin (Fintype.card κ)→ι=>Inner.inner ℂ (wickSampleWord A ξ (f∘e)) (wickFixedSubword fixed W (wickSampleWord A ξ (f∘e'))))
  have hsum: (∑ e:Equiv.Perm (Fin s),∑ e':Equiv.Perm (Fin s),
        wickIndependentExpect g (fun f:κ→ι=>Inner.inner ℂ ξ (((wickSortedTarget W e e').map (wickTokenEval fixed (wickPairOperator A) f)).prod ξ)))=
      wickIndependentExpect g (fun f:Fin s→ι=>∑ e:Equiv.Perm (Fin s),∑ e':Equiv.Perm (Fin s),
          Inner.inner ℂ (wickSampleWord A ξ (f∘e)) (wickFixedSubword fixed W (wickSampleWord A ξ (f∘e')))) := by
    rw [wickIndependentExpect_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [wickIndependentExpect_sum]
    apply Finset.sum_congr rfl
    intro e' _
    exact he e e'
  rw [hsum,←wickIndependentExpect_mul_const]
  apply congrArg (wickIndependentExpect g)
  funext f
  exact wickSorted_double_average (wickSampleWord A ξ) f (wickFixedSubword fixed W)

end
end YangEvenCuts
