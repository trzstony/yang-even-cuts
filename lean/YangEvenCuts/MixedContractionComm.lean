import YangEvenCuts.TwoFormPolarization

/-! Even pair contractions commute, including coincident indices. -/
namespace YangEvenCuts
open scoped BigOperators
section
variable {R:Type*} [Ring R] {ι:Type*}
variable (a:ι→R) (ha:∀ i j, a i*a j=-(a j*a i))

include ha in
theorem even_pair_commute_all (i j k l:ι) :
    (a i*a j)*(a k*a l)=(a k*a l)*(a i*a j) := by
  calc
    _ = a i*(a j*a k)*a l := by noncomm_ring
    _ = -(a i*a k*a j*a l) := by rw [ha j k]; noncomm_ring
    _ = -((a i*a k)*a j*a l) := by noncomm_ring
    _ = a k*a i*a j*a l := by rw [ha i k]; noncomm_ring
    _ = a k*a i*(a j*a l) := by noncomm_ring
    _ = -(a k*a i*a l*a j) := by rw [ha j l]; noncomm_ring
    _ = -(a k*(a i*a l)*a j) := by noncomm_ring
    _ = _ := by rw [ha i l]; noncomm_ring

end

theorem twoFormLower_commute {n:ℕ} (v w:Form (2*n) 2) :
    twoFormLower v*twoFormLower w=twoFormLower w*twoFormLower v := by
  unfold twoFormLower
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  apply Commute.sum_right
  intro k _
  apply Commute.sum_right
  intro l _
  apply Commute.smul_left
  apply Commute.smul_right
  exact even_pair_commute_all (Reused.ann (ι:=Fin (2*n))) ann_anti j i l k

end YangEvenCuts
