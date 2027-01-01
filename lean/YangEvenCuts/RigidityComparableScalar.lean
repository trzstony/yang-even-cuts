import YangEvenCuts.StringDeflateEndpoint
namespace YangEvenCuts
set_option maxHeartbeats 900000

noncomputable def rigidityA (a b c:ℝ):ℝ:=Real.sqrt (a*b/((b+c)*(a+c)))

theorem rigidity_weight_factor (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c):
    rigidityA a b c*Real.sqrt (a*(b+c))*Real.sqrt (b*(a+c))=a*b:=by
  unfold rigidityA
  have H:0≤a*b/((b+c)*(a+c)):=by positivity
  have H':0≤a*(b+c):=by positivity
  rw [←Real.sqrt_mul H,←Real.sqrt_mul (mul_nonneg H H')]
  have he:a*b/((b+c)*(a+c))*(a*(b+c))*(b*(a+c))=(a*b)^2:=by field_simp <;> ring
  rw [he,Real.sqrt_sq (mul_nonneg ha.le hb.le)]

/-- Direct quantitative spectral gap in the positive orthant. The proof
uses the exact weighted Laplacian identity, rather than compactness. -/
theorem rigidity_comparable_gap (r s t δ γ h1 h2 h3:ℝ)
    (hr:0<r) (hrs:r≤s) (hst:s≤t) (hδ:0<δ) (hδ1:δ≤1) (hrel:δ*s≤r)
    (hγ:0≤γ) (hγ1:γ<1) (hh1:0≤h1) (hh2:0≤h2) (hh3:0≤h3):
    2*(rigidityA r s t*h1*h2+rigidityA s t r*h2*h3+γ*rigidityA r t s*h1*h3)≤
      (1-(1-γ)*δ/16)*(h1^2+h2^2+h3^2):=by
  let w1:=Real.sqrt (r*(s+t))
  let w2:=Real.sqrt (s*(r+t))
  let w3:=Real.sqrt (t*(r+s))
  have hs:0<s:=lt_of_lt_of_le hr hrs
  have ht:0<t:=lt_of_lt_of_le hs hst
  have hw1:0<w1:=by unfold w1; positivity
  have hw2:0<w2:=by unfold w2; positivity
  have hw3:0<w3:=by unfold w3; positivity
  let x:=h1/w1
  let y:=h2/w2
  let z:=h3/w3
  have hx:h1=w1*x:=by unfold x; field_simp
  have hy:h2=w2*y:=by unfold y; field_simp
  have hz:h3=w3*z:=by unfold z; field_simp
  have hw1sq:w1^2=r*(s+t):=Real.sq_sqrt (by positivity)
  have hw2sq:w2^2=s*(r+t):=Real.sq_sqrt (by positivity)
  have hw3sq:w3^2=t*(r+s):=Real.sq_sqrt (by positivity)
  have h12:rigidityA r s t*w1*w2=r*s:=rigidity_weight_factor r s t hr hs ht
  have h23:rigidityA s t r*w2*w3=s*t:=by
    simpa only [w2,w3,add_comm r t,add_comm r s] using rigidity_weight_factor s t r hs ht hr
  have h13:rigidityA r t s*w1*w3=r*t:=by
    simpa only [w1,w3,add_comm s t] using rigidity_weight_factor r t s hr ht hs
  have hsq1:h1^2=r*(s+t)*x^2:=by rw [hx,mul_pow,hw1sq]
  have hsq2:h2^2=s*(r+t)*y^2:=by rw [hy,mul_pow,hw2sq]
  have hsq3:h3^2=t*(r+s)*z^2:=by rw [hz,mul_pow,hw3sq]
  have hcross12:rigidityA r s t*h1*h2=r*s*x*y:=by rw [hx,hy]; calc
    _=(rigidityA r s t*w1*w2)*x*y:=by ring
    _=_:=by rw [h12]
  have hcross23:rigidityA s t r*h2*h3=s*t*y*z:=by rw [hy,hz]; calc
    _=(rigidityA s t r*w2*w3)*y*z:=by ring
    _=_:=by rw [h23]
  have hcross13:γ*rigidityA r t s*h1*h3=γ*r*t*x*z:=by rw [hx,hz]; calc
    _=γ*(rigidityA r t s*w1*w3)*x*z:=by ring
    _=_:=by rw [h13]; ring
  have Hgap:h1^2+h2^2+h3^2-2*(rigidityA r s t*h1*h2+rigidityA s t r*h2*h3+γ*rigidityA r t s*h1*h3)=
      r*s*(x-y)^2+s*t*(y-z)^2+γ*r*t*(x-z)^2+(1-γ)*r*t*(x^2+z^2):=by
    rw [hsq1,hsq2,hsq3,hcross12,hcross23,hcross13]
    ring
  let b:ℝ:=(1-γ)*δ/16
  have hb:0<b:=by unfold b; positivity [sub_pos.mpr hγ1]
  have hb1:4*b≤1:=by unfold b; nlinarith [mul_nonneg (sub_nonneg.mpr hδ1) (sub_nonneg.mpr hγ1.le)]
  have hxbound:r*t*x^2≥(1/2)*h1^2:=by
    rw [hsq1]
    have H:=mul_le_mul_of_nonneg_right (show (1/2)*r*(s+t)≤r*t by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hst)]) (sq_nonneg x)
    nlinarith only [H]
  have hzbound:r*t*z^2≥δ/2*h3^2:=by
    rw [hsq3]
    have H:δ/2*(r+s)≤r:=by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hrs)]
    have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H ht.le) (sq_nonneg z)
    nlinarith only [HH]
  have Hy:s*t*(y-z)^2≥h2^2/4-h3^2:=by
    have H:s*t*(y-z)^2≥s*t*(y^2/2-z^2):=by nlinarith [mul_nonneg (mul_nonneg hs.le ht.le) (sq_nonneg (y-2*z))]
    have H1:s*t*y^2/2≥h2^2/4:=by
      rw [hsq2]
      have HH:=mul_le_mul_of_nonneg_right (show s*(r+t)/4≤s*t/2 by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr (hrs.trans hst))]) (sq_nonneg y)
      nlinarith only [HH]
    have H2:s*t*z^2≤h3^2:=by rw [hsq3]; nlinarith [mul_nonneg (mul_nonneg hr.le ht.le) (sq_nonneg z)]
    nlinarith only [H,H1,H2]
  have Hx: (1-γ)*r*t*(x^2+z^2)≥8*b*(h1^2+h3^2):=by
    have Hx':r*t*x^2≥δ/2*h1^2:=hxbound.trans' (by nlinarith [mul_nonneg (sub_nonneg.mpr hδ1) (sq_nonneg h1)])
    have H:=mul_le_mul_of_nonneg_left (add_le_add Hx' hzbound) (sub_nonneg.mpr hγ1.le)
    unfold b
    nlinarith only [H]
  have Hyy:4*b*(h2^2/4-h3^2)≤s*t*(y-z)^2:=by
    have H:=mul_le_mul_of_nonneg_left Hy hb.le
    have HH:=mul_le_of_le_one_left (show 0≤s*t*(y-z)^2 by positivity) hb1
    have H' := mul_le_mul_of_nonneg_left Hy (show 0≤4*b by positivity)
    exact H'.trans HH
  have Hfinal:b*(h1^2+h2^2+h3^2)≤
      r*s*(x-y)^2+s*t*(y-z)^2+γ*r*t*(x-z)^2+(1-γ)*r*t*(x^2+z^2):=by
    nlinarith only [Hx,Hyy,mul_nonneg hb.le (sq_nonneg h1),mul_nonneg hb.le (sq_nonneg h3),
      show 0≤r*s*(x-y)^2 by positivity,show 0≤γ*r*t*(x-z)^2 by positivity]
  change 2*(rigidityA r s t*h1*h2+rigidityA s t r*h2*h3+γ*rigidityA r t s*h1*h3)≤(1-b)*(h1^2+h2^2+h3^2)
  linarith only [Hgap,Hfinal]

end YangEvenCuts
