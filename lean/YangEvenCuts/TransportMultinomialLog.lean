import YangEvenCuts.TransportStirlingSharp
import YangEvenCuts.TransportLocalSlot
namespace YangEvenCuts
set_option maxHeartbeats 500000

noncomputable def transportMultinomialMass (r s t h i j:ℕ):ℝ:=
  let n:=r+s+t
  ((n.factorial:ℝ)/(h.factorial*i.factorial*j.factorial:ℝ))*
    ((r:ℝ)/n)^h*((s:ℝ)/n)^i*((t:ℝ)/n)^j

noncomputable def transportStirlingRemainder (n:ℕ):ℝ:=
  Real.log (n.factorial:ℝ)-((n:ℝ)*Real.log n-(n:ℝ)+(1/2:ℝ)*Real.log (2*Real.pi*(n:ℝ)))

theorem transportStirlingRemainder_bounds (n:ℕ) (hn:0<n):
    0≤transportStirlingRemainder n ∧ transportStirlingRemainder n≤1/(12*(n:ℝ)):=
  transport_log_factorial_sharp n hn

theorem transportMultinomialMass_pos (r s t h i j:ℕ) (hr:0 < r) (hs:0 < s) (ht:0 < t):
    0 < transportMultinomialMass r s t h i j:=by
  unfold transportMultinomialMass
  dsimp only
  positivity

theorem transportMultinomialMass_log (r s t h i j:ℕ)
    (hr:0 < r) (hs:0 < s) (ht:0 < t) (hh:0 < h) (hi:0 < i) (hj:0 < j)
    (hn:r+s+t=h+i+j):
    let n:=r+s+t
    Real.log (transportMultinomialMass r s t h i j)=
      transportStirlingRemainder n-transportStirlingRemainder h-transportStirlingRemainder i-transportStirlingRemainder j-
       Real.log (2*Real.pi*Real.sqrt ((r:ℝ)*s*t/n))-
      (1/2:ℝ)*(Real.log ((h:ℝ)/r)+Real.log ((i:ℝ)/s)+Real.log ((j:ℝ)/t))-
      ((h:ℝ)*Real.log ((h:ℝ)/r)+(i:ℝ)*Real.log ((i:ℝ)/s)+(j:ℝ)*Real.log ((j:ℝ)/t)):=by
  dsimp only
  let n:=r+s+t
  have hn0:0<n:=by omega
  have hr':0<(r:ℝ):=by exact_mod_cast hr
  have hs':0<(s:ℝ):=by exact_mod_cast hs
  have ht':0<(t:ℝ):=by exact_mod_cast ht
  have hh':0<(h:ℝ):=by exact_mod_cast hh
  have hi':0<(i:ℝ):=by exact_mod_cast hi
  have hj':0<(j:ℝ):=by exact_mod_cast hj
  have hn':0<(n:ℝ):=by exact_mod_cast hn0
  have hsum:(n:ℝ)=(h:ℝ)+i+j:=by exact_mod_cast hn
  unfold transportMultinomialMass
  dsimp only
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  unfold transportStirlingRemainder
  have hlog (m:ℕ) (hm:0<m):Real.log (2*Real.pi*(m:ℝ))=Real.log (2*Real.pi)+Real.log m:=
    Real.log_mul (by positivity) (by exact_mod_cast hm.ne')
  rw [hlog n hn0,hlog h hh,hlog i hi,hlog j hj]
  have hdet:Real.log (2*Real.pi*Real.sqrt ((r:ℝ)*s*t/n))=
      Real.log (2*Real.pi)+(1/2:ℝ)*(Real.log r+Real.log s+Real.log t-Real.log n):=by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
      Real.log_div (by positivity) hn'.ne',Real.log_mul (by positivity) ht'.ne',
      Real.log_mul hr'.ne' hs'.ne']
    ring
  rw [hdet]
  rw [Real.log_div hr'.ne' hn'.ne',Real.log_div hs'.ne' hn'.ne',Real.log_div ht'.ne' hn'.ne',
      Real.log_div hh'.ne' hr'.ne',Real.log_div hi'.ne' hs'.ne',Real.log_div hj'.ne' ht'.ne']
  rw [hsum]
  ring
end YangEvenCuts
