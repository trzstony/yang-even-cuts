import YangEvenCuts.FrameExteriorForms
import YangEvenCuts.VolumeTransfer

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}

theorem normSq_topCoefficient {d:ℕ} (x:Form d d) :
    normSq x=‖topCoefficient x‖^2 := by
  classical
  let I:DetIndex d d:=⟨Finset.univ,by simp⟩
  have hu:∀ J:DetIndex d d,J=I:=by
    intro J
    apply Subtype.ext
    exact Finset.eq_univ_of_card J.val (by simpa using J.property)
  unfold normSq topCoefficient
  rw [Finset.sum_eq_single I,Finset.sum_eq_single I]
  · intro J _ h; exact (h (hu J)).elim
  · simp
  · intro J _ h; exact (h (hu J)).elim
  · simp

theorem frameExteriorForm_regrade (e:Frame (2*n)) {k l:ℕ} (h:k=l) (x:Form (2*n) k) :
    frameExteriorForm e (regrade h x)=regrade h (frameExteriorForm e x) := by
  subst l
  rfl

theorem frameExterior_volume3_norm {r s t:ℕ} (e:Frame (2*(r+s+t)))
    (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)) (z:Form (2*(r+s+t)) (2*t)) :
    ‖volume3 (frameExteriorForm e x) (frameExteriorForm e y) (frameExteriorForm e z)‖=
    ‖volume3 x y z‖ := by
  unfold volume3
  rw [←frameExteriorForm_wedge,←frameExteriorForm_wedge,←frameExteriorForm_regrade]
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [←normSq_topCoefficient,←normSq_topCoefficient,frameExteriorForm_normSq]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [←normSq_topCoefficient,←normSq_topCoefficient,frameExteriorForm_normSq]

end
end YangEvenCuts
