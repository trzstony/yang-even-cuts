import YangEvenCuts.InverseLocalSpectrum
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

noncomputable def inverseLocalZ (s t j:ℝ):ℝ:=2*j/(s-t+Real.sqrt ((s-t)^2+4*j^2))

theorem inverseLocal_line (s t j:ℝ) (hD:0<s-t) (hj:0≤j):
    let z:=inverseLocalZ s t j
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    0≤z ∧ s+j*z=L ∧ j+t*z=L*z ∧ -s*z+j= -l*z ∧ -j*z+t=l :=by
  let d:=s-t
  let R:=Real.sqrt (d^2+4*j^2)
  let z:=inverseLocalZ s t j
  let L:=inverseLocalHi s t j
  let l:=inverseLocalLo s t j
  have hd:0<d:=hD
  have hR:0≤R:=Real.sqrt_nonneg _
  have hR2:R^2=d^2+4*j^2:=Real.sq_sqrt (by positivity)
  have H:0<d+R:=by linarith
  have hz:z=2*j/(d+R):=rfl
  have hL:L=(s+t+R)/2:=rfl
  have hl:l=(s+t-R)/2:=rfl
  have h1:s+j*z=L:=by
    rw [hz,hL]
    field_simp [H.ne']
    dsimp only [d] at hR2 ⊢
    nlinarith only [hR2]
  have h2:j+t*z=L*z:=by
    rw [hz,hL]
    field_simp [H.ne']
    dsimp only [d]
    ring
  refine ⟨by change 0≤z; rw [hz]; positivity,h1,h2,?_,?_⟩
  · change -s*z+j= -l*z
    rw [hl,hz]
    field_simp [H.ne']
    dsimp only [d]
    ring
  · change -j*z+t=l
    rw [hl]; nlinarith only [h1,hL]

theorem inverseLocal_D (a b c p:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (hs:a+b+c=1):
    let A:=inverseLocalAlpha a b c
    let B:=inverseLocalBeta a b c
    let D:=fun p=>inverseLocalS A p-inverseLocalT B p
    D b=(1-b)*(1-2*a)/(c*(1+a/b)) ∧
    D p-D b=2*a/(c*(1+a/b))*(p-b):=by
  dsimp [inverseLocalAlpha,inverseLocalBeta,inverseLocalS,inverseLocalT]
  constructor <;> rw [show c=1-a-b by linarith] <;>
    field_simp [hb.ne',show 1-a-b≠0 by linarith,show b+a≠0 by positivity] <;> ring

theorem inverseLocal_D_bounds (a b c:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1):
    let A:=inverseLocalAlpha a b c
    let B:=inverseLocalBeta a b c
    let D:=fun p=>inverseLocalS A p-inverseLocalT B p
    1/12≤D b ∧ 0≤2*a/(c*(1+a/b)) ∧ 2*a/(c*(1+a/b))≤2*(a/b):=by
  have hb:0<b:=ha.trans_le hab
  have hc:0<c:=hb.trans_le hbc
  have ha3:a≤1/3:=by linarith
  have hb2:b≤1/2:=by linarith
  have hc1:c≤1:=by linarith
  have e0:0<a/b:=div_pos ha hb
  have e1:a/b≤1:=(div_le_one hb).2 hab
  have hden:0<c*(1+a/b):=by positivity
  refine ⟨?_,by positivity,?_⟩
  · rw [(inverseLocal_D a b c b ha hb hc hs).1]
    apply (le_div_iff₀ hden).2
    have htop:1/6≤(1-b)*(1-2*a):=by
      nlinarith only [mul_nonneg (show 0≤1-b by linarith) (show 0≤1-2*a-1/3 by linarith),hb2]
    have hden2:c*(1+a/b)≤2:=by nlinarith only [mul_le_mul_of_nonneg_left e1 hc.le,hc1]
    linarith
  · apply (div_le_iff₀ hden).2
    have h1:(a/b)*b=a:=div_mul_cancel₀ _ hb.ne'
    nlinarith only [h1,mul_nonneg e0.le (sub_nonneg.mpr hbc),mul_nonneg hc.le (sq_nonneg (a/b))]

end YangEvenCuts
