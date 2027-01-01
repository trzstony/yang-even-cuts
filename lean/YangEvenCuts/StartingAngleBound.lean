import YangEvenCuts.StartingReturnLower
import YangEvenCuts.StartingEndpoint

namespace YangEvenCuts

theorem starting_angle_bound {r s t:ℕ} (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s))
    (z:HilbertForm (2*(r+s+t)) (2*t)) (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=
      (maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ)) :
    let ν:=startNu (2*r) (2*s) (2*t)
    let P:ℝ:=2*(s:ℝ)*min ν (1-ν)
    Real.exp (-8)/(3*(r:ℝ))≤startingReturn (WithLp.ofLp y) (min ν (1-ν)) ∧
      (2*(r:ℝ))/4≤P ∧ P≤2*(2*(r:ℝ)) := by
  have hs:0<s:=hr.trans_le hrs
  have ht:0<t:=hs.trans_le hst
  have hnum:=startNu_bounds (2*(r:ℝ)) (2*(s:ℝ)) (2*(t:ℝ)) (by positivity)
    (by exact_mod_cast Nat.mul_le_mul_left 2 hrs) (by exact_mod_cast Nat.mul_le_mul_left 2 hst)
  exact ⟨(envelope_inverse_lower r s t hr hrs hst).trans (startingMax_endpoint hr hs ht x y z hx hy hz he),
    hnum.2.2.1,hnum.2.2.2⟩

end YangEvenCuts
