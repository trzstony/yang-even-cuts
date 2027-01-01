import YangEvenCuts.TransportCenteredTriangle
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 400000
variable {A:Type*} [AddCommMonoid A]

theorem transport_triangle_collapse (n:ℕ) (f:ℕ→ℕ→ℕ→A)
    (hf:∀ h i j:ℕ,h+i+j≠n→f h i j=0):
    (∑ h∈Finset.range (n+1),∑ i∈Finset.range (n+1),∑ j∈Finset.range (n+1),f h i j)=
      ∑ p∈transportMultiTriangle n,f p.1 p.2 (n-p.1-p.2):=by
  classical
  unfold transportMultiTriangle
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with hhi
  · rw [Finset.sum_eq_single (n-h-i)]
    · intro j hj hne
      exact hf h i j (by omega)
    · intro H
      exact False.elim (H (Finset.mem_range.mpr (by omega)))
  · apply Finset.sum_eq_zero
    intro j hj
    exact hf h i j (by omega)

end YangEvenCuts
