import YangEvenCuts.SectorYangRatios
namespace YangEvenCuts
set_option maxHeartbeats 500000

theorem sector_paired_gap_nonneg (r s n a b c d:ℝ) (hr:0≤r) (hs:0≤s) (hm:0<r+s) (hn:r+s≤n):
    n*(n-r-s)*a^2*c^2+n/(r+s)*(s*a*d+r*b*c)^2 ≤
      ((n-r)*a^2+r*b^2)*((n-s)*c^2+s*d^2):=by
  have H:=sector_paired_algebra_gap r s n a b c d hm
  have h:0≤r*s*((a*c-b*d)^2+(n-r-s)/(r+s)*(a*d-b*c)^2):=by positivity [show 0≤n-r-s by linarith]
  linarith

theorem sector_paired_gap_eq (r s n a b c d:ℝ)
    (hr:0<r) (hs:0<s) (hn:r+s<n) (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d)
    (hx:0<a+b) (hy:0<c+d)
    (he:n*(n-r-s)*a^2*c^2+n/(r+s)*(s*a*d+r*b*c)^2 =
      ((n-r)*a^2+r*b^2)*((n-s)*c^2+s*d^2)):
    a=b ∧ c=d ∧ 0<a ∧ 0<c:=by
  have H:=sector_paired_algebra_gap r s n a b c d (by positivity)
  rw [he,sub_self] at H
  have hrs:(r*s)≠0:=mul_ne_zero hr.ne' hs.ne'
  have hp:0<(n-r-s)/(r+s):=div_pos (by linarith) (by positivity)
  have hsum:(a*c-b*d)^2+(n-r-s)/(r+s)*(a*d-b*c)^2=0:=
    (mul_eq_zero.mp H.symm).resolve_left hrs
  have h1: (a*c-b*d)^2=0:=by nlinarith only [hsum,sq_nonneg (a*c-b*d),mul_nonneg hp.le (sq_nonneg (a*d-b*c))]
  have h2:(a*d-b*c)^2=0:=by
    rw [h1,zero_add] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hp.ne'
  have h3:a*c=b*d:=by nlinarith only [h1]
  have h4:a*d=b*c:=by nlinarith only [h2]
  have hh:(a-b)*(c+d)=0:=by nlinarith only [h3,h4]
  have hab:a=b:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hy.ne')
  have ha':0<a:=by linarith
  have hcd:a*(c-d)=0:=by rw [mul_sub,h3,←hab,h4,sub_self]
  have hcd':c=d:=sub_eq_zero.mp ((mul_eq_zero.mp hcd).resolve_left ha'.ne')
  exact ⟨hab,hcd',ha',by linarith⟩

end YangEvenCuts
