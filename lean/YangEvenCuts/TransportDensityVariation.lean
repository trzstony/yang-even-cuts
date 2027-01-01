import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace YangEvenCuts
set_option maxHeartbeats 400000
noncomputable def transportCenteredQuadratic (r s t x y:ℝ):ℝ:=x^2/r+y^2/s+(x+y)^2/t

theorem transport_square_variation (x l d:ℝ) (hd:0≤d) (h:|x-l|≤d):
    |x^2-l^2|≤d*(2*|l|+d):=by
  have hh:|x+l|≤d+2*|l|:=by
    calc
      _=|x-l+2*l|:=by ring_nf
      _≤|x-l|+|2*l|:=abs_add_le _ _
      _≤d+2*|l|:=by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; exact add_le_add h le_rfl
  rw [show x^2-l^2=(x-l)*(x+l) by ring,abs_mul]
  calc
    _≤d*(d+2*|l|):=mul_le_mul h hh (abs_nonneg _) hd
    _=_:=by ring

theorem transport_density_quadratic_variation (r s t x y l j:ℝ)
    (hr:0<r) (hs:0 < s) (ht:0 < t)
    (hx:|x-l|≤1) (hy:|y-j|≤1):
    |transportCenteredQuadratic r s t x y-transportCenteredQuadratic r s t l j|≤
      (2*|l|+1)/r+(2*|j|+1)/s+2*(2*|l+j|+2)/t:=by
  have hxy:|x+y-(l+j)|≤2:=by
    calc
      _=|x-l+(y-j)|:=by ring_nf
      _≤|x-l|+|y-j|:=abs_add_le _ _
      _≤2:=by linarith
  have h₁:=transport_square_variation x l 1 (by norm_num) hx
  have h₂:=transport_square_variation y j 1 (by norm_num) hy
  have h₃:=transport_square_variation (x+y) (l+j) 2 (by norm_num) hxy
  unfold transportCenteredQuadratic
  rw [show x^2/r+y^2/s+(x+y)^2/t-(l^2/r+j^2/s+(l+j)^2/t)=
    (x^2-l^2)/r+(y^2-j^2)/s+((x+y)^2-(l+j)^2)/t by ring]
  calc
    _≤|(x^2-l^2)/r+(y^2-j^2)/s|+|((x+y)^2-(l+j)^2)/t|:=abs_add_le _ _
    _≤|(x^2-l^2)/r|+|(y^2-j^2)/s|+|((x+y)^2-(l+j)^2)/t|:=
      add_le_add (abs_add_le _ _) le_rfl
    _≤_:=by
      rw [abs_div,abs_div,abs_div,abs_of_pos hr,abs_of_pos hs,abs_of_pos ht]
      simp only [one_mul] at h₁ h₂
      exact add_le_add (add_le_add (div_le_div_of_nonneg_right h₁ hr.le) (div_le_div_of_nonneg_right h₂ hs.le))
        (div_le_div_of_nonneg_right h₃ ht.le)

noncomputable def transportCenteredDensity (r s t x y:ℝ):ℝ:=
  Real.exp (-transportCenteredQuadratic r s t x y/2)/(2*Real.pi*Real.sqrt (r*s*t/(r+s+t)))

theorem transport_centered_density_log (r s t x y:ℝ) (hr:0<r) (hs:0 < s) (ht:0 < t):
    Real.log (transportCenteredDensity r s t x y)=
      -transportCenteredQuadratic r s t x y/2-Real.log (2*Real.pi*Real.sqrt (r*s*t/(r+s+t))):=by
  unfold transportCenteredDensity
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp]

theorem transport_density_log_variation (r s t x y l j:ℝ)
    (hr:0<r) (hs:0 < s) (ht:0 < t)
    (hx:|x-l|≤1) (hy:|y-j|≤1):
    |Real.log (transportCenteredDensity r s t x y)-Real.log (transportCenteredDensity r s t l j)|≤
      ((2*|l|+1)/r+(2*|j|+1)/s+2*(2*|l+j|+2)/t)/2:=by
  rw [transport_centered_density_log _ _ _ _ _ hr hs ht,transport_centered_density_log _ _ _ _ _ hr hs ht]
  rw [show -transportCenteredQuadratic r s t x y/2-Real.log (2*Real.pi*Real.sqrt (r*s*t/(r+s+t)))-
      (-transportCenteredQuadratic r s t l j/2-Real.log (2*Real.pi*Real.sqrt (r*s*t/(r+s+t))))=
      -(transportCenteredQuadratic r s t x y-transportCenteredQuadratic r s t l j)/2 by ring,
      abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact div_le_div_of_nonneg_right (transport_density_quadratic_variation r s t x y l j hr hs ht hx hy) (by norm_num)
end YangEvenCuts
