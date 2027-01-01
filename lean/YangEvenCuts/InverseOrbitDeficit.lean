import YangEvenCuts.InverseModeReturn
import YangEvenCuts.InversePlaneReturn
import YangEvenCuts.InverseOrbitContinuity
import YangEvenCuts.InversePhysicalDeficit
import YangEvenCuts.InverseDyadic
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseOrbit_return_invariant (f x:PlaneFock n) (hf:InverseFixedParity 0 f) (hx:x∈inverseOrbit f)
    (θ:ℝ) (hθ:0<θ) (hπ:θ ≤ Real.pi/2):
    majoranaRotationReturn x θ=majoranaRotationReturn f θ:=by
  apply inverseOrbit_return_of_generators f hf θ _ x hx
  intro A hA y p hp
  cases hA with
  | mode e=>exact inverseMode_return e θ hθ hπ y
  | toggle i=>exact inverseToggle_return i y p hp θ
  | plane i j hij ζ hζ t=>exact inversePlane_return i j hij ζ hζ t θ y

theorem inverseOrbit_small_deficit (f:PlaneFock n) (hn:‖f‖=1) (hf:InverseFixedParity 0 f) (hd:0<n)
    (B z h:ℝ) (hz:0<z) (hzB:z ≤ B) (hB:B ≤ 1/2) (hP:1/2 ≤ inverseP f z) (hh:0<h) (hhz:h ≤ z):
    (h/z)*(inverseP f z-inverseP f (2*z))/8-2*(1-inverseP f B)*(h/z)^2 ≤ 1-majoranaRotationReturn f (inverseAngle h):=by
  obtain ⟨x,hx,hmax,hM⟩:=inverseOrbit_diagonal_max f z hz
  have hxn:‖x‖=1:=(inverseOrbit_norm f x hx).trans hn
  have hP' : 1/2 ≤ ‖inverseDamp z x‖^2:=by rw [hmax]; exact hP
  have hΔ:1-‖inverseDamp z x‖^2 ≤ 1-inverseP f B:=by rw [hmax]; linarith [inverseP_mono f z B hzB]
  have hD:= (inverseP_drop_at_max f x z B hz.le hzB hn hx hmax).1
  rw [←hmax] at hM
  have hp:0<2*n:=by omega
  have hθ:0< inverseAngle h:=Real.arctan_pos.mpr (Real.sqrt_pos.2 hh)
  have hπ:inverseAngle h ≤ Real.pi/2:=(Real.arctan_lt_pi_div_two _).le
  have he:=inverseOrbit_return_invariant f x hf hx (inverseAngle h) hθ hπ
  rw [←he]
  rcases inverseOrbit_fixed_parity f x hf hx with hpar|hpar
  · exact inversePhysical_deficit x 0 hpar hp hxn z h (1-inverseP f B) (inverseP f z-inverseP f (2*z)) hz (hzB.trans hB) hh hhz hP' hΔ hD hM
  · exact inversePhysical_deficit x 1 hpar hp hxn z h (1-inverseP f B) (inverseP f z-inverseP f (2*z)) hz (hzB.trans hB) hh hhz hP' hΔ hD hM

theorem inverseOrbit_good_band (f:PlaneFock n) (hn:‖f‖=1) (hf:InverseFixedParity 0 f) (hd:0<n)
    (B z h:ℝ) (hz:0<z) (hzB:z ≤ B) (hB:B ≤ 1/2) (hP:1/2 ≤ inverseP f z)
    (hΔ:0<1-inverseP f B) (hD:0 < inverseP f z-inverseP f (2*z))
    (hh:0<h) (hhz:h ≤ z)
    (hlo:(inverseP f z-inverseP f (2*z))/(1024*(1-inverseP f B)) ≤ h/z)
    (hhi:h/z ≤ (inverseP f z-inverseP f (2*z))/(32*(1-inverseP f B))):
    (inverseP f z-inverseP f (2*z))^2/(16384*(1-inverseP f B)) ≤ 1-majoranaRotationReturn f (inverseAngle h):=
  inverse_deficit_good_band h z (inverseP f z-inverseP f (2*z)) (1-inverseP f B) _ hz hD hΔ hlo hhi
    (inverseOrbit_small_deficit f hn hf hd B z h hz hzB hB hP hh hhz)

end YangEvenCuts
