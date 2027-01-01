import YangEvenCuts.MajoranaReturn
import YangEvenCuts.StartingAngleBound

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem majoranaReturn_gradeEmbed {d p:ℕ} (f:Form d p) (θ:ℝ) (hθ:0≤θ) (hθπ:θ≤Real.pi/2) :
    majoranaRotationReturn (gradeEmbed f) θ=startingReturn f (Real.sin θ^2) := by
  rcases eq_or_lt_of_le hθ with rfl|hp
  · rw [majoranaRotationReturn_zero,Real.sin_zero,zero_pow (by decide : (2:ℕ)≠0),
      startingReturn_symm,sub_zero,startingReturn_one,show (4:ℕ)=2*2 by decide,pow_mul,gradeEmbed_norm]
  rw [majoranaRotationReturn_physical _ _ hp hθπ,physicalRotationReturn_angle _ _]
  · rw [startingReturn_symm]
    unfold startingReturn
    apply Finset.sum_congr rfl
    intro a _
    rw [pow_mul,pow_mul,show 1-Real.sin θ^2=Real.cos θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ],
      show 1-Real.cos θ^2=Real.sin θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
  · exact hp
  · exact hθπ

end YangEvenCuts
