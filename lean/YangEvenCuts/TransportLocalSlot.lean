import YangEvenCuts.TransportLocalTaylor
namespace YangEvenCuts
set_option maxHeartbeats 400000

theorem transport_slot_entropy (r l:ℝ) (hr:0<r) (hl:|l|≤r/2):
    |(r+l)*Real.log ((r+l)/r)-l-l^2/(2*r)|≤2*|l|^3/r^2:=by
  let x:=l/r
  have hx:|x|≤1/2:=by
    unfold x
    rw [abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).2 (by linarith)
  have hh:=mul_le_mul_of_nonneg_left (transport_entropy_cubic_error x hx) hr.le
  have he:r*((1+x)*Real.log (1+x)-x-x^2/2)=
      (r+l)*Real.log ((r+l)/r)-l-l^2/(2*r):=by
    unfold x
    rw [show 1+l/r=(r+l)/r by field_simp]
    field_simp
    <;> ring
  calc
    _=r*|(1+x)*Real.log (1+x)-x-x^2/2|:=by rw [←he,abs_mul,abs_of_pos hr]
    _≤r*(2*|x|^3):=hh
    _=_:=by unfold x; rw [abs_div,abs_of_pos hr,div_pow]; field_simp <;> ring

theorem transport_slot_log (r l:ℝ) (hr:0<r) (hl:|l|≤r/2):
    |Real.log ((r+l)/r)|≤2*|l|/r:=by
  have hx:|l/r|≤1/2:=by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).2 (by linarith)
  have hh:=transport_log_small (l/r) hx
  rw [show 1+l/r=(r+l)/r by field_simp,abs_div,abs_of_pos hr] at hh
  exact hh.trans_eq (by ring)
end YangEvenCuts
