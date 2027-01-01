import YangEvenCuts.InverseDampNumeric
import YangEvenCuts.InverseMExpansion
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 450000

theorem inverse_high_tail_bound (s:Finset ℕ) (A:ℕ→ℝ) (h z Δ:ℝ)
    (hh:0≤h) (hz:0<z) (hhz:h≤z) (hA:∀ j∈s,0≤A j) (hdeg:∀ j∈s,2≤j)
    (ht:∑ j∈s,z^j*A j≤2*Δ):
    ∑ j∈s,h^j*A j≤2*Δ*(h/z)^2:=by
  have hq:0≤h/z:=by positivity
  have hq1:h/z≤1:=(div_le_one hz).mpr hhz
  calc
    _≤∑ j∈s,(h/z)^2*(z^j*A j):=by
      apply Finset.sum_le_sum
      intro j hj
      have he:h^j=(h/z)^j*z^j:=by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hz.ne')]
      rw [he,mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 (hdeg j hj)) (by positivity [hA j hj])
    _=(h/z)^2*(∑ j∈s,z^j*A j):=by rw [Finset.mul_sum]
    _≤(h/z)^2*(2*Δ):=mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _=_:=by ring

theorem inverse_deficit_small_angle (P m D Δ h z V M₁ tail:ℝ)
    (hP:1/2≤P) (hm:0≤m) (hz:0<z) (hh:0≤h) (hhz:h≤z)
    (hD:D≤z*m) (hV:P+(3/8)*h*m≤V) (hM₁:M₁≤P*m/2)
    (ht:tail≤2*Δ*(h/z)^2):
    V^2-P^2-h*M₁-tail≥(h/z)*D/8-2*Δ*(h/z)^2:=by
  have hV0:0≤V:=by nlinarith [mul_nonneg hh hm]
  have hPV:0≤P+(3/8)*h*m:=by positivity
  have H:=pow_le_pow_left₀ hPV hV 2
  have H₁:=mul_le_mul_of_nonneg_left hM₁ hh
  have H₂:=mul_le_mul_of_nonneg_left hD (show 0≤h/z/8 by positivity)
  have H₂':h*D/z/8≤h*m/8:=by
    convert H₂ using 1 <;> field_simp <;> ring
  have H₃:=mul_le_mul_of_nonneg_right hP (show 0≤h*m by positivity)
  have H₄:0≤(h*m)^2:=sq_nonneg _
  have H₅:V^2-P^2-h*M₁-tail≥h*P*m/4-2*Δ*(h/z)^2:=by nlinarith only [H,H₁,ht,H₄]
  have H₆:h*m/8≤h*P*m/4:=by nlinarith only [H₃]
  have H₇:(h/z)*D/8=h*D/z/8:=by ring
  linarith only [H₅,H₆,H₂',H₇]

theorem inverse_deficit_good_band (h z D Δ deficit:ℝ) (hz:0<z) (hD:0<D) (hΔ:0<Δ)
    (hlo:D/(1024*Δ)≤h/z) (hhi:h/z≤D/(32*Δ))
    (hd:deficit≥(h/z)*D/8-2*Δ*(h/z)^2):
    D^2/(16384*Δ)≤deficit:=by
  have hq:0<h/z:=lt_of_lt_of_le (by positivity) hlo
  have h₁:32*Δ*(h/z)≤D:=by
    have HH:= (le_div_iff₀ (show 0<32*Δ by positivity)).mp hhi
    linarith only [HH]
  have h₂:=mul_le_mul_of_nonneg_right h₁ (show 0≤h/z by positivity)
  have h₃: D^2/(16384*Δ)≤(h/z)*D/16:=by
    have HH:=mul_le_mul_of_nonneg_right hlo hD.le
    convert mul_le_mul_of_nonneg_right HH (show 0≤(1/16:ℝ) by norm_num) using 1 <;> ring
  nlinarith only [hd,h₂,h₃]
end YangEvenCuts
