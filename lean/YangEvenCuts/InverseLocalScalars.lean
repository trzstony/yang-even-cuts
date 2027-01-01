import YangEvenCuts.InverseTriangleRecovery
namespace YangEvenCuts
open scoped BigOperators Matrix
set_option maxHeartbeats 500000

noncomputable def inverseLocalAlpha (a b c:ℝ):ℝ:=(1-b)/(c*(1+a/b))
noncomputable def inverseLocalBeta (a b c:ℝ):ℝ:=(a/b)*(1-a)/(c*(1+a/b))
noncomputable def inverseLocalQ (a b c:ℝ):ℝ:=1+a*b/c

theorem inverseLocal_scalar_weights (a b c:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1):
    let u:=fractionU a b c
    let w:=fractionU₂ b a c
    (weightedA u w)^4=inverseLocalAlpha a b c ∧
    (weightedB u w)^4=inverseLocalBeta a b c ∧
    dilationG u^2=inverseLocalQ a b c:=by
  have hb:0<b:=ha.trans_le hab
  have hc:0<c:=hb.trans_le hbc
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  let u:=fractionU a b c
  let w:=fractionU₂ b a c
  have hu:fractionU b a c=u:=by unfold u fractionU; rw [mul_comm]
  have h:=fractionWeights_exact b a c hb ha hc (by linarith)
  rw [hu] at h
  dsimp only at h
  refine ⟨?_,?_,?_⟩
  · rw [h.2.2.2.2.1,div_pow,fractionV_four b hb hb1,fractionV_four c hc hc1]
    unfold inverseLocalAlpha
    field_simp
    nlinarith only [hs]
  · rw [h.2.2.2.2.2,div_pow,fractionV_four a ha ha1,fractionV_four c hc hc1]
    unfold inverseLocalBeta
    field_simp
    nlinarith only [hs]
  · unfold inverseLocalQ
    rw [dilationG_sq,fractionU,Real.sq_sqrt (by positivity)]

theorem inverseLocal_scalar_bounds (a b c:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1):
    let A:=inverseLocalAlpha a b c
    let B:=inverseLocalBeta a b c
    let q:=inverseLocalQ a b c
    0<A ∧ A≤1 ∧ 0<B ∧ B≤1 ∧ a/b/2≤B ∧ B≤3*(a/b) ∧
    1≤q ∧ q≤4/3 ∧ Real.sqrt B/q≤12/13:=by
  let ell:=a/b
  let A:=inverseLocalAlpha a b c
  let B:=inverseLocalBeta a b c
  let q:=inverseLocalQ a b c
  have hb:0<b:=ha.trans_le hab
  have hc:0<c:=hb.trans_le hbc
  have hc3:1/3≤c:=by linarith
  have ha3:a≤1/3:=by linarith
  have ha1:0<1-a:=by linarith
  have hb1:0<1-b:=by linarith
  have hc1:c≤1:=by linarith
  have he:0<ell:=div_pos ha hb
  have he1:ell≤1:=(div_le_one hb).2 hab
  have hea:ell*b=a:=div_mul_cancel₀ _ hb.ne'
  have hden:0<c*(1+ell):=by positivity
  have hA:0<A:=div_pos hb1 hden
  have hB:0<B:=div_pos (mul_pos he ha1) hden
  have hA1:A≤1:=by
    apply (div_le_one hden).2
    nlinarith only [hs,hea,mul_nonneg he.le (sub_nonneg.mpr hbc)]
  have hB1:B≤1:=by
    apply (div_le_one hden).2
    have h1:ell*(1-a)=a+ell*c:=by rw [show 1-a=b+c by linarith,mul_add,hea]
    nlinarith only [h1,hab,hbc]
  have hBlow:ell/2≤B:=by
    apply (le_div_iff₀ hden).2
    have hbase:c*(1+ell)≤2*(1-a):=by
      have h:=mul_le_mul_of_nonneg_left he1 hc.le
      nlinarith only [h,hs,hb.le]
    nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hbase)]
  have hBhi:B≤3*ell:=by
    apply (div_le_iff₀ hden).2
    have hbase:1-a≤3*(c*(1+ell)):=by nlinarith only [hc3,ha.le,mul_nonneg hc.le he.le]
    nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hbase)]
  have hq:1≤q:=by unfold q inverseLocalQ; linarith [div_nonneg (mul_nonneg ha.le hb.le) hc.le]
  have hqhi:q≤4/3:=by
    unfold q inverseLocalQ
    have h:(a*b/c)≤a:=by apply (div_le_iff₀ hc).2; nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hbc)]
    linarith
  refine ⟨hA,hA1,hB,hB1,hBlow,hBhi,hq,hqhi,?_⟩
  have hsB:Real.sqrt B≤1:=Real.sqrt_le_one.mpr hB1
  have hq0:0<q:=by linarith
  apply (div_le_iff₀ hq0).2
  by_cases h:a≤c/2
  · have hB34:B≤3/4:=by
      apply (div_le_iff₀ hden).2
      have h1:ell*(1-a)=a+ell*c:=by rw [show 1-a=b+c by linarith,mul_add,hea]
      nlinarith only [h1,h,mul_le_mul_of_nonneg_left he1 hc.le]
    have hsqrt:Real.sqrt B≤12/13:=by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Real.sq_sqrt hB.le]
      linarith
    linarith
  · have hbc2:c/2<b:=lt_of_not_ge h |>.trans_le hab
    have ha6:1/6<a:=by linarith
    have habc:1/12≤a*b/c:=by
      apply (le_div_iff₀ hc).2
      nlinarith only [mul_nonneg ha.le (show 0≤b-c/2 by linarith),mul_nonneg hc.le (show 0≤a-1/6 by linarith)]
    have hq13:13/12≤q:=by unfold q inverseLocalQ; linarith
    linarith

theorem inverseLocal_det (a b c p:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (hs:a+b+c=1):
    let A:=inverseLocalAlpha a b c
    let B:=inverseLocalBeta a b c
    let q:=inverseLocalQ a b c
    (q-(1-p+A*p))*(q-B*(1-p))-A*B*p*(1-p)=B*(p-b)^2:=by
  dsimp [inverseLocalAlpha,inverseLocalBeta,inverseLocalQ]
  rw [show c=1-a-b by linarith]
  field_simp [hb.ne',show 1-a-b≠0 by linarith,show b+a≠0 by positivity]
  <;> ring

end YangEvenCuts
