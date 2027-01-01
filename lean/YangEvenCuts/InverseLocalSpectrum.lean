import YangEvenCuts.InverseLocalScalars
namespace YangEvenCuts
open scoped BigOperators Matrix
set_option maxHeartbeats 500000

noncomputable def inverseLocalHi (s t j:ℝ):ℝ:=(s+t+Real.sqrt ((s-t)^2+4*j^2))/2
noncomputable def inverseLocalLo (s t j:ℝ):ℝ:=(s+t-Real.sqrt ((s-t)^2+4*j^2))/2

theorem inverseLocal_roots (s t j:ℝ):
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    L+l=s+t ∧ L*l=s*t-j^2 ∧ s≤L ∧ t≤L ∧ l≤s ∧ l≤t:=by
  let Δ:=Real.sqrt ((s-t)^2+4*j^2)
  have hΔ0:0≤Δ:=Real.sqrt_nonneg _
  have hΔ2:Δ^2=(s-t)^2+4*j^2:=Real.sq_sqrt (by positivity)
  have h1:s-t≤Δ:=by
    by_cases h:s-t≤0
    · linarith
    · exact le_of_sq_le_sq (by nlinarith [sq_nonneg j]) hΔ0
  have h2:t-s≤Δ:=by
    by_cases h:t-s≤0
    · linarith
    · exact le_of_sq_le_sq (by nlinarith [sq_nonneg j]) hΔ0
  change (s+t+Δ)/2+(s+t-Δ)/2=s+t ∧
    (s+t+Δ)/2*((s+t-Δ)/2)=s*t-j^2 ∧ _ 
  refine ⟨by ring,by nlinarith only [hΔ2],?_,?_,?_,?_⟩
  · change s≤(s+t+Δ)/2; linarith
  · change t≤(s+t+Δ)/2; linarith
  · change (s+t-Δ)/2≤s; linarith
  · change (s+t-Δ)/2≤t; linarith

theorem inverseLocal_root_bounds (s t j q:ℝ) (hs:0≤s) (ht:0≤t) (hpsd:0≤s*t-j^2)
    (hqs:s≤q) (hqt:t≤q) (hdet:0≤(q-s)*(q-t)-j^2):
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    0≤l ∧ l≤L ∧ L≤q ∧ (q-L)*(q-l)=(q-s)*(q-t)-j^2:=by
  let L:=inverseLocalHi s t j
  let l:=inverseLocalLo s t j
  obtain ⟨htr,hprod,hL1,hL2,hl1,hl2⟩:=inverseLocal_roots s t j
  change L+l=s+t at htr
  change L*l=s*t-j^2 at hprod
  change s≤L at hL1
  change t≤L at hL2
  change l≤s at hl1
  change l≤t at hl2
  have hL0:0≤L:=hs.trans hL1
  have hl0:0≤l:=by
    by_cases h:L=0
    · have hst0:s=0 ∧ t=0:=by constructor <;> linarith
      linarith
    · exact nonneg_of_mul_nonneg_left (by rw [mul_comm,hprod]; exact hpsd) (lt_of_le_of_ne hL0 (Ne.symm h))
  have hll:l≤L:=hl1.trans hL1
  have hdet':(q-L)*(q-l)=(q-s)*(q-t)-j^2:=by linear_combination hprod-q*htr
  have hqL:L≤q:=by
    by_cases h:q-l=0
    · have he:s=q:=by linarith
      have he':t=q:=by linarith
      linarith
    · have hql:0<q-l:=lt_of_le_of_ne (sub_nonneg.mpr (hl1.trans hqs)) (Ne.symm h)
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [mul_comm,hdet']; exact hdet) hql)
  exact ⟨hl0,hll,hqL,hdet'⟩

noncomputable def inverseLocalS (A p:ℝ):ℝ:=1-p+A*p
noncomputable def inverseLocalT (B p:ℝ):ℝ:=B*(1-p)
noncomputable def inverseLocalJ (A B p:ℝ):ℝ:=Real.sqrt (A*B*p*(1-p))

theorem inverseLocal_spectrum (a b c p:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1) (hp:0≤p) (hp1:p≤1):
    let A:=inverseLocalAlpha a b c
    let B:=inverseLocalBeta a b c
    let q:=inverseLocalQ a b c
    let s:=inverseLocalS A p
    let t:=inverseLocalT B p
    let j:=inverseLocalJ A B p
    let L:=inverseLocalHi s t j
    let l:=inverseLocalLo s t j
    0≤l/q ∧ l/q≤L/q ∧ L/q≤1 ∧
    l/q≤12/13 ∧ Real.sqrt B*(1-p)/q≤12/13 ∧
    (a/b)/4*(p-b)^2≤1-L/q:=by
  let A:=inverseLocalAlpha a b c
  let B:=inverseLocalBeta a b c
  let q:=inverseLocalQ a b c
  let s:=inverseLocalS A p
  let t:=inverseLocalT B p
  let j:=inverseLocalJ A B p
  let L:=inverseLocalHi s t j
  let l:=inverseLocalLo s t j
  obtain ⟨hA,hA1,hB,hB1,hBlow,hBhi,hq,hqhi,hkap⟩:=inverseLocal_scalar_bounds a b c ha hab hbc hs
  have hq0:0<q:=by linarith
  have hS:0≤s:=by unfold s inverseLocalS; exact add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hA.le hp)
  have hS1:s≤1:=by unfold s inverseLocalS; nlinarith only [mul_nonneg hp (sub_nonneg.mpr hA1)]
  have hT:0≤t:=mul_nonneg hB.le (sub_nonneg.mpr hp1)
  have hTB:t≤B:=by unfold t inverseLocalT; nlinarith only [mul_nonneg hB.le hp]
  have hJ:j^2=A*B*p*(1-p):=Real.sq_sqrt (by positivity)
  have hpsd:s*t-j^2=B*(1-p)^2:=by unfold s t inverseLocalS inverseLocalT; rw [hJ]; ring
  have hdet:(q-s)*(q-t)-j^2=B*(p-b)^2:=by
    unfold s t inverseLocalS inverseLocalT
    rw [hJ]
    exact inverseLocal_det a b c p ha (ha.trans_le hab) ((ha.trans_le hab).trans_le hbc) hs
  obtain ⟨hl0,hll,hLq,hdet'⟩:=inverseLocal_root_bounds s t j q hS hT (by rw [hpsd]; positivity)
    (hS1.trans hq) (hTB.trans (hB1.trans hq)) (by rw [hdet]; positivity)
  change 0≤l at hl0
  change l≤L at hll
  change L≤q at hLq
  change (q-L)*(q-l)=(q-s)*(q-t)-j^2 at hdet'
  have hsmall:l≤B:=(inverseLocal_roots s t j).2.2.2.2.2.trans hTB
  have hBsq:B≤Real.sqrt B:=by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hB.le]
    nlinarith only [mul_nonneg hB.le (sub_nonneg.mpr hB1)]
  have hodd:Real.sqrt B*(1-p)≤Real.sqrt B:=by nlinarith only [mul_nonneg (Real.sqrt_nonneg B) hp]
  refine ⟨div_nonneg hl0 hq0.le,div_le_div_of_nonneg_right hll hq0.le,(div_le_one hq0).2 hLq,
    (div_le_div_of_nonneg_right (hsmall.trans hBsq) hq0.le).trans hkap,
    (div_le_div_of_nonneg_right hodd hq0.le).trans hkap,?_⟩
  have hdetle:B*(p-b)^2≤q*(q-L):=by
    rw [←hdet,←hdet']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hLq) hl0]
  have hq2:q^2≤2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hqhi) (show 0≤q+4/3 by linarith)]
  have hdef:0≤1-L/q:=sub_nonneg.mpr ((div_le_one hq0).2 hLq)
  have heq:q*(q-L)=q^2*(1-L/q):=by field_simp <;> ring
  rw [heq] at hdetle
  have hfin:(a/b)/2*(p-b)^2≤2*(1-L/q):=
    (mul_le_mul_of_nonneg_right hBlow (sq_nonneg _)).trans (hdetle.trans (mul_le_mul_of_nonneg_right hq2 hdef))
  linarith only [hfin]

end YangEvenCuts
