import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace YangEvenCuts

theorem transport_correlation_half (r s t:ℝ) (hr:0<r) (hs:0<s) (hrs:r≤s) (hst:s≤t):
    Real.sqrt (r*s/((s+t)*(r+t)))≤1/2:=by
  have ht:0<t:=hs.trans_le hst
  have hden:0<(s+t)*(r+t):=by positivity
  have h₁:2*r≤r+t:=by linarith
  have h₂:2*s≤s+t:=by linarith
  have hm:=mul_le_mul h₂ h₁ (by positivity:0≤2*r) (by positivity:0≤s+t)
  have hfrac:r*s/((s+t)*(r+t))≤1/4:=(div_le_iff₀ hden).2 (by nlinarith only [hm])
  calc
    _≤Real.sqrt (1/4:ℝ):=Real.sqrt_le_sqrt hfrac
    _=1/2:=by rw [show (1/4:ℝ)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem transport_covariance_det (r s t:ℝ) (hr:0<r) (hs:0<s) (ht:0<t):
    let n:=r+s+t
    (r-r^2/n)*(s-s^2/n)-(r*s/n)^2=r*s*t/n:=by
  dsimp only
  field_simp
  <;> ring
end YangEvenCuts
