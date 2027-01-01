import YangEvenCuts.TwoFormLowerBridge
import YangEvenCuts.GenericPairIterate

/-! Transport dimension-free operator commutator estimates from the
actual normalized unitary two-form normal form. -/
namespace YangEvenCuts
open scoped BigOperators

theorem twoFormLower_iter_bound {n : ℕ} (w : Form (2*n) 2) (hw : IsUnit w)
    (us : List Bool) (x : PlaneFock n) :
    ‖alIter (twoFormLower w) us x‖≤2^us.length*‖x‖ := by
  obtain ⟨e,b,hb,hbn,he⟩ := twoForm_unit_frame n w hw
  have hlow : twoFormLower w=gpWeighted (frameAnn e) b := by
    rw [twoFormLower_frame w e b he]
    rfl
  rw [hlow]
  exact gp_iter_bound (frameAnn e) (frameAnn_CAR e) b hbn us x

theorem twoFormLower_commutator_bound {n : ℕ} (w : Form (2*n) 2) (hw:IsUnit w) (x : PlaneFock n) :
    ‖opComm (twoFormLower w) (star (twoFormLower w)) x‖≤‖x‖ := by
  simpa [alIter,alJ] using twoFormLower_iter_bound w hw [] x

#print axioms twoFormLower_iter_bound
end YangEvenCuts
