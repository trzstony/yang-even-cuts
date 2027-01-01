import YangEvenCuts.TransportDensityVariation
import Mathlib.Tactic.FieldSimp
namespace YangEvenCuts
set_option maxHeartbeats 400000

theorem transport_covariance_inverse_quadratic (r s t x y:ℝ) (hr:0<r) (hs:0 < s) (ht:0 < t):
    let n:=r+s+t
    let R:=r*(s+t)/n
    let S:=s*(r+t)/n
    let C:=-r*s/n
    (S*x^2-2*C*x*y+R*y^2)/(R*S-C^2)=transportCenteredQuadratic r s t x y:=by
  dsimp only
  let n:=r+s+t
  have hn:0<n:=by dsimp [n]; positivity
  have hd:r*(s+t)/n*(s*(r+t)/n)-(-r*s/n)^2=r*s*t/n:=by
    unfold n
    field_simp
    <;> ring
  change (s*(r+t)/n*x^2-2*(-r*s/n)*x*y+r*(s+t)/n*y^2)/
      (r*(s+t)/n*(s*(r+t)/n)-(-r*s/n)^2)=_
  rw [hd]
  unfold transportCenteredQuadratic
  field_simp
  <;> ring

theorem transport_triangular_inverse_quadratic (a b c R S C x y:ℝ)
    (ha:a≠0) (hc:c≠0) (hR:R=a^2) (hS:S=b^2+c^2) (hC:C=a*b):
    (x/a)^2+((y-b*x/a)/c)^2=(S*x^2-2*C*x*y+R*y^2)/(R*S-C^2):=by
  rw [hR,hS,hC,show a^2*(b^2+c^2)-(a*b)^2=a^2*c^2 by ring]
  field_simp
  <;> ring

theorem transport_covariance_density_match (r s t a b c x y:ℝ) (hr:0<r) (hs:0 < s) (ht:0 < t)
    (ha:0<a) (hc:0<c)
    (hR:a^2=r*(s+t)/(r+s+t)) (hS:b^2+c^2=s*(r+t)/(r+s+t))
    (hC:a*b= -r*s/(r+s+t)):
    Real.exp (-((x/a)^2+((y-b*x/a)/c)^2)/2)/(2*Real.pi*a*c)=transportCenteredDensity r s t x y:=by
  let n:=r+s+t
  have hn:0<n:=by unfold n; positivity
  have hd:(a*c)^2=r*s*t/n:=by
    calc
      _=a^2*(b^2+c^2)-(a*b)^2:=by ring
      _=(r*(s+t)/n)*(s*(r+t)/n)-(-r*s/n)^2:=by rw [hR,hS,hC]
      _=_:=by unfold n; field_simp <;> ring
  have hsqrt:Real.sqrt (r*s*t/n)=a*c:=by rw [←hd,Real.sqrt_sq (by positivity)]
  have hQ: (x/a)^2+((y-b*x/a)/c)^2=transportCenteredQuadratic r s t x y:=by
    rw [transport_triangular_inverse_quadratic a b c (r*(s+t)/n) (s*(r+t)/n) (-r*s/n) x y ha.ne' hc.ne' hR.symm hS.symm hC.symm]
    exact transport_covariance_inverse_quadratic r s t x y hr hs ht
  rw [hQ,transportCenteredDensity]
  change Real.exp _/(2*Real.pi*a*c)=Real.exp _/(2*Real.pi*Real.sqrt (r*s*t/n))
  rw [hsqrt]
  ring
end YangEvenCuts
