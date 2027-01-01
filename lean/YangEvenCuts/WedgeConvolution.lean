import YangEvenCuts.ShuffleAlgebra
import YangEvenCuts.GradeFock
import YangEvenCuts.VolumeMultilinear

/-! Associativity on the full coefficient space, with grade embedding
proved separately. No grade transport is hidden in the algebra. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def wedgeKernel {d:ℕ} (I J K:Finset (Fin d)) : ℂ :=
  if Disjoint I J ∧ I∪J=K then shuffleSign I J else 0

theorem wedgeKernel_assoc {d:ℕ} (I J K S:Finset (Fin d)) :
    ∑ L:Finset (Fin d), wedgeKernel I J L*wedgeKernel L K S =
      ∑ L:Finset (Fin d), wedgeKernel J K L*wedgeKernel I L S := by
  classical
  rw [Finset.sum_eq_single (I∪J),Finset.sum_eq_single (J∪K)]
  · unfold wedgeKernel
    simp only [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.union_assoc,and_true]
    by_cases hIJ:Disjoint I J <;> by_cases hJK:Disjoint J K <;>
      by_cases hIK:Disjoint I K <;> by_cases hS:I∪(J∪K)=S <;>
      simp only [hIJ,hJK,hIK,hS,true_and,and_true,false_and,and_false,if_true,if_false,mul_zero,zero_mul]
    exact shuffleSign_cocycle I J K hIJ hJK
  · intro L _ hL
    unfold wedgeKernel
    rw [if_neg (fun h => hL h.2.symm),zero_mul]
  · simp
  · intro L _ hL
    unfold wedgeKernel
    rw [if_neg (fun h => hL h.2.symm),zero_mul]
  · simp

noncomputable def coefficientWedge {d:ℕ} (x y:Finset (Fin d)→ℂ) : Finset (Fin d)→ℂ :=
  fun S => ∑ I,∑ J,wedgeKernel I J S*x I*y J

theorem coefficientWedge_assoc {d:ℕ} (x y z:Finset (Fin d)→ℂ) :
    coefficientWedge (coefficientWedge x y) z=coefficientWedge x (coefficientWedge y z) := by
  classical
  funext S
  let F := fun (I J K L:Finset (Fin d)) =>
    wedgeKernel I J L*wedgeKernel L K S*x I*y J*z K
  let G := fun (I J K L:Finset (Fin d)) =>
    wedgeKernel J K L*wedgeKernel I L S*x I*y J*z K
  have hL : coefficientWedge (coefficientWedge x y) z S=∑ I,∑ J,∑ K,∑ L,F I J K L := by
    unfold coefficientWedge
    simp only [Finset.mul_sum,Finset.sum_mul]
    calc
      _ = ∑ L,∑ K,∑ I,∑ J,F I J K L := by
        apply Finset.sum_congr rfl; intro L _
        apply Finset.sum_congr rfl; intro K _
        apply Finset.sum_congr rfl; intro I _
        apply Finset.sum_congr rfl; intro J _
        unfold F; ring
      _ = ∑ K,∑ I,∑ J,∑ L,F I J K L := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro K _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro I _
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro I _
        rw [Finset.sum_comm]
  have hR : coefficientWedge x (coefficientWedge y z) S=∑ I,∑ J,∑ K,∑ L,G I J K L := by
    unfold coefficientWedge
    simp only [Finset.mul_sum]
    calc
      _ = ∑ I,∑ L,∑ J,∑ K,G I J K L := by
        apply Finset.sum_congr rfl; intro I _
        apply Finset.sum_congr rfl; intro L _
        apply Finset.sum_congr rfl; intro J _
        apply Finset.sum_congr rfl; intro K _
        unfold G; ring
      _ = _ := by
        apply Finset.sum_congr rfl; intro I _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro J _
        rw [Finset.sum_comm]
  rw [hL,hR]
  apply Finset.sum_congr rfl; intro I _
  apply Finset.sum_congr rfl; intro J _
  apply Finset.sum_congr rfl; intro K _
  unfold F G
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,wedgeKernel_assoc]

end YangEvenCuts
