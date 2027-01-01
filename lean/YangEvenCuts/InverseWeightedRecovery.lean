import YangEvenCuts.InverseFirstRecovery
import YangEvenCuts.InverseTriangleRecovery
import YangEvenCuts.InverseLVolume
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1000000

theorem inverseWeighted_recovery (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x y z:PlaneFock (r+s+t)) (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y)
    (hnx:‖x‖=1) (hny:‖y‖=1) (hnz:‖z‖=1)
    (η C K:ℝ) (hη:0<η) (hη1:η≤1) (hC:0≤C) (hK:0≤K)
    (hmean:inverseDegreeMean y≤C*s)
    (hnear:1-‖transportWeightedVolume r s t x y z‖^4≤K*(r:ℝ)^(-η)):
    let n:=r+s+t
    let a:ℝ:=(r:ℝ)/n
    let b:ℝ:=(s:ℝ)/n
    let c:ℝ:=(t:ℝ)/n
    let D:=max 1 (2^32*K*(1+Real.log (2+3*C)+12/η)^3)
    ∃ G:PlaneFock n,G∈inversePairedSet n ∧ InverseFixedParity 0 G ∧ ‖G‖=1 ∧
      1-(inverseL (fractionU b a c) (fractionU₂ b a c) G x)^2≤
        K*(r:ℝ)^(-η)+Real.sqrt (24*D*(r:ℝ)^(-η/2)):=by
  let n:=r+s+t
  let a:ℝ:=(r:ℝ)/n
  let b:ℝ:=(s:ℝ)/n
  let c:ℝ:=(t:ℝ)/n
  let u:=fractionU a b c
  let w:=fractionU₂ a b c
  have hn:0<(n:ℝ):=by unfold n; positivity
  have hs:0<s:=hr.trans_le hrs
  have ht:0<t:=hs.trans_le hst
  have ha:0<a:=by unfold a; positivity
  have hb:0<b:=by unfold b; positivity
  have hc:0<c:=by unfold c; positivity
  have hab:a≤b:=div_le_div_of_nonneg_right (by exact_mod_cast hrs) hn.le
  have hbc:b≤c:=div_le_div_of_nonneg_right (by exact_mod_cast hst) hn.le
  have hsum:a+b+c=1:=by unfold a b c n; push_cast; field_simp
  have hu:0<u:=(fractionWeights_exact a b c ha hb hc hsum).1
  have hw:0<w:=(fractionWeights_exact a b c ha hb hc hsum).2.1
  let θ:=inverseAngle ((a/b)/c)
  obtain ⟨hθ,hπ,hv,hσ,hτ,hB⟩:=inverseTriangle_angle a b c ha hab hbc hsum
  change Real.cos θ/Real.sin θ=w at hv
  have hM:0 ≤ inverseDegreeMean y:=Finset.sum_nonneg (fun S _=>mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hel:a/b=(r:ℝ)/s:=by unfold a b; field_simp
  have hbM:min (Real.sin θ^2) (Real.cos θ^2)*inverseDegreeMean y≤(3*C)*(r:ℝ):=by
    calc
      _≤(3*(a/b))*inverseDegreeMean y:=mul_le_mul_of_nonneg_right hB hM
      _≤(3*(a/b))*(C*s):=mul_le_mul_of_nonneg_left hmean (by positivity)
      _=_:=by rw [hel]; field_simp; <;> ring
  have hvol:=inverseL_volume_bound r s t hr hs ht x y z
  change ‖transportWeightedVolume r s t x y z‖ ≤ inverseL u w x y*‖z‖ at hvol
  rw [hnz,mul_one] at hvol
  have hL:1-(inverseL u w x y)^4≤K*(r:ℝ)^(-η):=by
    have HH:=pow_le_pow_left₀ (norm_nonneg _) hvol 4
    linarith only [HH,hnear]
  have hfour:=inverseL_four_le_return u w hu hw x y hx hy hnx.le
  have hnorm:=inverseH_norm_sq w y 0 hy
  rw [hny,one_pow] at hnorm
  have hL1:(inverseL u w x y)^2≤1:=by
    have h:=hfour.trans hnorm
    rw [show (4:ℕ)=2*2 by decide,pow_mul,←one_pow 2] at h
    exact le_of_sq_le_sq h (by norm_num)
  have hL2:1-(inverseL u w x y)^2≤K*(r:ℝ)^(-η):=by
    have h:=mul_le_mul_of_nonneg_left hL1 (sq_nonneg (inverseL u w x y))
    nlinarith only [h,hL]
  have hxe:IsEvenFock x:=by intro S he; apply hx; simpa [Nat.even_iff] using he
  obtain ⟨G,hG,hGe,hGn,hdis,hstab⟩:=inverseFirst_recovery u θ (r:ℝ) η (3*C) K x y hu hθ hπ hτ hx hy hnx hny
    (by omega) (by exact_mod_cast hr) hη hη1 (by positivity) hK hbM (by rwa [hv])
  rw [hv] at hstab
  refine ⟨G,hG,hGe,hGn,?_⟩
  have hswap:=inverseTriangle_exchange a b c ha hb hc hsum x G hxe
  change inverseL u w x G=_ at hswap
  rw [←hswap]
  linarith only [hL2,(abs_le.mp hstab).2]

end YangEvenCuts
