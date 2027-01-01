import YangEvenCuts.GradePowerTransfer

/-! Real volume slot symmetry for even grades, allowing the same
shift transfer theorem to be used for any ordered pair of slots. -/
namespace YangEvenCuts
open scoped InnerProductSpace
theorem fullVolume_swap12 {d k l m:ℕ} (x:Form d k) (y:Form d l) (z:Form d m)
    (hk:Even k) :
    fullVolume (gradeEmbed x) (gradeEmbed y) (gradeEmbed z)=
      fullVolume (gradeEmbed y) (gradeEmbed x) (gradeEmbed z) := by
  unfold fullVolume
  rw [coefficientWedge_even_comm x y hk]

theorem fullVolume_swap23 {d k l m:ℕ} (x:Form d k) (y:Form d l) (z:Form d m)
    (hl:Even l) :
    fullVolume (gradeEmbed x) (gradeEmbed y) (gradeEmbed z)=
      fullVolume (gradeEmbed x) (gradeEmbed z) (gradeEmbed y) := by
  unfold fullVolume
  rw [coefficientWedge_assoc,coefficientWedge_even_comm y z hl,← coefficientWedge_assoc]

theorem volume3_fullVolume {r s t:ℕ}
    (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)) (z:Form (2*(r+s+t)) (2*t)) :
    volume3 x y z=fullVolume (gradeEmbed x) (gradeEmbed y) (gradeEmbed z) := by
  unfold volume3
  rw [fullVolume_grade (by omega : 2*r+2*s+2*t=2*(r+s+t))]

end YangEvenCuts
