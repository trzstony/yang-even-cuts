import YangEvenCuts.StartingEnvelopeBound
import YangEvenCuts.MaximizingPairHodge

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem physicalStartingState_hodge_norm {d k l:ℕ} (h:k+l=d) (w:ℝ) (f:Form d k) :
    ‖physicalStartingState w (hodge h f)‖^2=‖physicalStartingState w f‖^2 := by
  rw [physicalStartingState_norm (by omega),physicalStartingState_norm (by omega),
    physicalRotationWeighted_return,physicalRotationWeighted_return,hodge_rotation_return h]

theorem startingMax_product {r s t:ℕ} (hr:0<r) (hs:0<s) (ht:0<t)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=
      (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ))
    (u:ℝ) (hu:0≤u) (hu1:u<1) :
    let n:=r+s+t
    let a:=slotFraction n r
    let b:=slotFraction n s
    let c:=slotFraction n t
    let F:=maximalVolumeSq (2*n) (2*r) (2*s) (2*t)
    (F/weightedEnvelope r s t)^2*‖physicalStartingState (startingRatio u) (WithLp.ofLp z)‖^2≤
      ‖physicalStartingState (startingRatio (startingAngleParameter a c u)) (WithLp.ofLp x)‖^2*
      ‖physicalStartingState (startingRatio (startingAngleParameter b c u)) (WithLp.ofLp y)‖^2 := by
  let n:=r+s+t
  let a:=slotFraction n r
  let b:=slotFraction n s
  let c:=slotFraction n t
  let M:=maxVolume (2*n) (2*r) (2*s) (2*t)
  let F:=maximalVolumeSq (2*n) (2*r) (2*s) (2*t)
  let W:=weightedEnvelope r s t
  have hW:0<W:=weightedEnvelope_pos _ _ _
  have hh:=startingEnvelope_bound hr hs ht u hu hu1 (WithLp.ofLp x) (WithLp.ofLp y)
  dsimp only at hh
  rw [maximizing_pair_hodge x y z hx hy hz he,physicalStartingState_real_scale_norm,physicalStartingState_hodge_norm] at hh
  change M^4*‖physicalStartingState (startingRatio u) (WithLp.ofLp z)‖^2≤
    W^2*‖physicalStartingState (startingRatio (startingAngleParameter a c u)) (WithLp.ofLp x)‖^2*
      ‖physicalStartingState (startingRatio (startingAngleParameter b c u)) (WithLp.ofLp y)‖^2 at hh
  change (F/W)^2*‖physicalStartingState (startingRatio u) (WithLp.ofLp z)‖^2≤_
  have heF:F=M^2:=rfl
  rw [heF,div_pow,← pow_mul]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hW)).mpr
  convert hh using 1 <;> ring

end YangEvenCuts
