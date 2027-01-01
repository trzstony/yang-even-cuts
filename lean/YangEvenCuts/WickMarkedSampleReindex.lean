import YangEvenCuts.WickIndependentExpectation

namespace YangEvenCuts
open scoped BigOperators
section
variable {κ κ' ι:Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype ι] [DecidableEq ι]

noncomputable def wickSampleReindex (e:κ≃κ') : (κ→ι)≃(κ'→ι) :=
  Equiv.arrowCongr e (Equiv.refl ι)

theorem wickSampleReindex_apply (e:κ≃κ') (f:κ→ι) :
    wickSampleReindex e f=f∘e.symm:=rfl

theorem wickIndependentWeight_reindex (g:ι→ℝ) (e:κ≃κ') (f:κ→ι) :
    wickIndependentWeight g f=wickIndependentWeight g (wickSampleReindex e f) := by
  unfold wickIndependentWeight
  exact Fintype.prod_equiv e _ _ (fun k=>by simp [wickSampleReindex])

theorem wickIndependentExpect_reindex (g:ι→ℝ) (e:κ≃κ') (F:(κ'→ι)→ℂ) :
    wickIndependentExpect g (fun f:κ→ι=>F (wickSampleReindex e f))=wickIndependentExpect g F := by
  unfold wickIndependentExpect
  exact Fintype.sum_equiv (wickSampleReindex e) _ _ (fun f=>by rw [wickIndependentWeight_reindex g e f])

end
end YangEvenCuts
