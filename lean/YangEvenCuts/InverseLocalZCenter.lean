import YangEvenCuts.InverseLocalGeneral
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverseLocalZ_center (a b c:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1):
    let A:=inverseLocalAlpha a b c
    let B:=inverseLocalBeta a b c
    let s:=inverseLocalS A b
    let t:=inverseLocalT B b
    let j:=inverseLocalJ A B b
    (inverseLocalZ s t j)^2=a/(1-a):=by
  let A:=inverseLocalAlpha a b c
  let B:=inverseLocalBeta a b c
  let q:=inverseLocalQ a b c
  let s:=inverseLocalS A b
  let t:=inverseLocalT B b
  let j:=inverseLocalJ A B b
  let L:=inverseLocalHi s t j
  let l:=inverseLocalLo s t j
  let z:=inverseLocalZ s t j
  have hb:0<b:=ha.trans_le hab
  have hc:0<c:=hb.trans_le hbc
  have hb1:b<1:=by linarith
  have ha1:0<1-a:=by linarith
  obtain ⟨hA,hA1,hB,hB1,hBlo,hBhi,hq,hqhi,hkap⟩:=inverseLocal_scalar_bounds a b c ha hab hbc hs
  have hj:j^2=A*B*b*(1-b):=Real.sq_sqrt (by positivity)
  have hdet:(q-s)*(q-t)-j^2=0:=by
    rw [show (q-s)*(q-t)-j^2=B*(b-b)^2 by
      unfold s t inverseLocalS inverseLocalT
      rw [hj]
      exact inverseLocal_det a b c b ha hb hc hs]
    ring
  have htr:L+l=s+t:=(inverseLocal_roots s t j).1
  have hprod:L*l=s*t-j^2:=(inverseLocal_roots s t j).2.1
  have hh:(q-L)*(q-l)=0:=by
    calc
      _=(q-s)*(q-t)-j^2:=by linear_combination hprod-q*htr
      _=0:=hdet
  have hlq:l<q:=by
    have h:= (inverseLocal_spectrum a b c b ha hab hbc hs hb.le hb1.le).2.2.2.1
    change l/q≤12/13 at h
    have hq0:0<q:=by linarith
    have hh:12/13< (1:ℝ):=by norm_num
    exact (div_lt_one hq0).1 (h.trans_lt hh)
  have hL:L=q:=by
    rcases mul_eq_zero.mp hh with h|h
    · linarith
    · linarith
  have hd:0<s-t:=(by norm_num:0<(1:ℝ)/12).trans_le (inverseLocal_D_bounds a b c ha hab hbc hs).1
  obtain ⟨hz,h1,h2,_,_⟩:=inverseLocal_line s t j hd (Real.sqrt_nonneg _)
  change s+j*z=L at h1
  change j+t*z=L*z at h2
  have hform:(q-t)*z^2=q-s:=by
    rw [hL] at h1 h2
    nlinarith only [h1,congrArg (fun x:ℝ=>x*z) h2]
  have htq:0<q-t:=by
    have h: t≤1-b:=mul_le_of_le_one_left (sub_nonneg.mpr hb1.le) hB1
    linarith
  have hident:(q-s)*(1-a)=a*(q-t):=by
    unfold q s t inverseLocalQ inverseLocalS inverseLocalT A B inverseLocalAlpha inverseLocalBeta
    rw [show c=1-a-b by linarith]
    field_simp [hb.ne',show 1-a-b≠0 by linarith,show a+b≠0 by positivity,show b+a≠0 by positivity] <;> ring
  change z^2=a/(1-a)
  apply (eq_div_iff ha1.ne').2
  apply mul_left_cancel₀ htq.ne'
  calc
    _=(q-t)*z^2*(1-a):=by ring
    _=(q-s)*(1-a):=by rw [hform]
    _=a*(q-t):=hident
    _=_:=by ring

end YangEvenCuts
