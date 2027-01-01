import YangEvenCuts.InverseLocalZLipschitz
import YangEvenCuts.InverseProductTop
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseProductZ_sq (a b c p:ℝ)
    (h:0 ≤ inverseLocalAlpha a b c*inverseLocalBeta a b c*p*(1-p)):
    (inverseProductZ a b c p)^2=
      inverseLocalRatio (inverseLocalS (inverseLocalAlpha a b c) p-inverseLocalT (inverseLocalBeta a b c) p)
        (inverseLocalAlpha a b c*inverseLocalBeta a b c*p*(1-p)):=by
  unfold inverseProductZ inverseLocalZ inverseLocalJ inverseLocalRatio
  rw [div_pow,mul_pow,Real.sq_sqrt h]
  norm_num

theorem inverseProductZ_bounds (a b c p:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1)
    (hp:0≤p) (hp1:p≤1)
    (hD:1/24 ≤ inverseLocalS (inverseLocalAlpha a b c) p-inverseLocalT (inverseLocalBeta a b c) p):
    let z:=inverseProductZ a b c p
    0≤z ∧ z^2≤1728*(a/b) ∧ |z^2-a/(1-a)|≤500000000*(a/b)*|p-b|:=by
  let A:=inverseLocalAlpha a b c
  let B:=inverseLocalBeta a b c
  let ell:=a/b
  let D:=fun p=>inverseLocalS A p-inverseLocalT B p
  let J:=fun p=>A*B*p*(1-p)
  have hb:0<b:=ha.trans_le hab
  have hc:0<c:=hb.trans_le hbc
  have hb1:b≤1:=by linarith
  have hel:0<ell:=div_pos ha hb
  have hel1:ell≤1:=(div_le_one hb).2 hab
  obtain ⟨hA,hA1,hB,hB1,hBlo,hBhi,hq,hqhi,hkap⟩:=inverseLocal_scalar_bounds a b c ha hab hbc hs
  have hDupper (x:ℝ) (hx:0≤x) (hx1:x≤1):D x≤1:=by
    unfold D inverseLocalS inverseLocalT
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hA1),mul_nonneg hB.le (sub_nonneg.mpr hx1)]
  have hJbound (x:ℝ) (hx:0≤x) (hx1:x≤1):0≤J x ∧ J x≤3*ell:=by
    have hAB:A*B≤B:=mul_le_of_le_one_left hB.le hA1
    have hJ1:J x≤A*B:=by
      unfold J
      have h0:0≤A*B:=mul_nonneg hA.le hB.le
      have H:=mul_le_of_le_one_right (mul_nonneg h0 hx) (show 1-x≤1 by linarith)
      have H2:=mul_le_of_le_one_right h0 hx1
      linarith only [H,H2]
    exact ⟨by unfold J; positivity,hJ1.trans (hAB.trans hBhi)⟩
  have hDcenter:1/12≤D b:=(inverseLocal_D_bounds a b c ha hab hbc hs).1
  have hDb:1/24≤D b:=by linarith
  have hDdiff:|D p-D b|≤2*(ell*|p-b|):=by
    rw [(inverseLocal_D a b c p ha hb hc hs).2,abs_mul,abs_of_nonneg (inverseLocal_D_bounds a b c ha hab hbc hs).2.1]
    have H:=mul_le_mul_of_nonneg_right (inverseLocal_D_bounds a b c ha hab hbc hs).2.2 (abs_nonneg (p-b))
    change _≤2*ell*|p-b| at H
    linarith
  have hJdiff:|J p-J b|≤3*(ell*|p-b|):=by
    unfold J
    rw [show A*B*p*(1-p)-A*B*b*(1-b)=A*B*(p-b)*(1-p-b) by ring,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg hA.le hB.le)]
    have hsg:|1-p-b|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
    have H:=mul_le_of_le_one_right (mul_nonneg (mul_nonneg hA.le hB.le) (abs_nonneg (p-b))) hsg
    have H2:=mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hB.le hA1).trans hBhi) (abs_nonneg (p-b))
    change _≤3*ell*|p-b| at H2
    linarith only [H,H2]
  have hpJ:=hJbound p hp hp1
  have hbJ:=hJbound b hb.le hb1
  have hJp3:J p≤3:=hpJ.2.trans (by linarith)
  have hJb3:J b≤3:=hbJ.2.trans (by linarith)
  have hratio:=inverseLocalRatio_lipschitz (D p) (D b) (J p) (J b) (ell*|p-b|) hD (hDupper p hp hp1)
    hDb (hDupper b hb.le hb1) hpJ.1 hJp3 hbJ.1 hJb3 (by positivity) hDdiff hJdiff
  have he:(inverseProductZ a b c p)^2=inverseLocalRatio (D p) (J p):=inverseProductZ_sq a b c p hpJ.1
  have he':(inverseProductZ a b c b)^2=inverseLocalRatio (D b) (J b):=inverseProductZ_sq a b c b hbJ.1
  have hcenter:inverseProductZ a b c b^2=a/(1-a):=inverseLocalZ_center a b c ha hab hbc hs
  rw [←he,←he',hcenter] at hratio
  refine ⟨(inverseLocal_line _ _ _ ((by norm_num:0<(1:ℝ)/24).trans_le hD) (Real.sqrt_nonneg _)).1,?_,?_⟩
  · rw [he]
    unfold inverseLocalRatio
    obtain ⟨hlo,hhi⟩:=inverseLocalRatio_den_bounds (D p) (J p) hD (hDupper p hp hp1) hpJ.1 hJp3
    have hh:(1/144:ℝ)≤(D p+Real.sqrt ((D p)^2+4*J p))^2:=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (show 0≤D p+Real.sqrt ((D p)^2+4*J p)+1/12 by linarith)]
    apply (div_le_iff₀ (by positivity : 0<(D p+Real.sqrt ((D p)^2+4*J p))^2)).2
    have HH:=mul_le_mul_of_nonneg_left hh (show 0≤1728*ell by positivity)
    linarith only [HH,hpJ.2]
  · linarith only [hratio]

end YangEvenCuts
