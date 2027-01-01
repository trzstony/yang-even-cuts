import YangEvenCuts.StartingTriangleWeights
import YangEvenCuts.EnvelopeExactConstant

namespace YangEvenCuts

noncomputable def startingRatio (u:ℝ) := u/startingAngleH u
noncomputable def startTriU (a b c u:ℝ) : ℝ :=
  let X:=startingTriangleX a (startingAngleParameter a c u)
  let Y:=startingTriangleX b (startingAngleParameter b c u)
  let Z:=startingTriangleX c u
  (X^2+Y^2-Z^2)/Real.sqrt (triDelta X Y Z)
noncomputable def startTriV (a b c u:ℝ) : ℝ :=
  let X:=startingTriangleX a (startingAngleParameter a c u)
  let Y:=startingTriangleX b (startingAngleParameter b c u)
  let Z:=startingTriangleX c u
  (Y^2+Z^2-X^2)/Real.sqrt (triDelta X Y Z)

theorem dilationG_startingRatio (u:ℝ) (hu:0≤u) (hu1:u<1) :
    (dilationG (startingRatio u))⁻¹=startingAngleH u := by
  have hh:=startingAngleH_pos u hu hu1
  have hsq:startingAngleH u^2=1-u^2:=Real.sq_sqrt (by nlinarith)
  have he:(dilationG (startingRatio u)*startingAngleH u)^2=1^2:=by
    rw [mul_pow,dilationG_sq]
    unfold startingRatio
    rw [div_pow]
    field_simp [hh.ne']
    nlinarith only [hsq]
  have hprod:dilationG (startingRatio u)*startingAngleH u=1:=
    le_antisymm (le_of_sq_le_sq he.le (by norm_num)) (le_of_sq_le_sq he.ge (mul_pos (dilationG_pos _) hh).le)
  field_simp [(dilationG_pos _).ne']
  linarith only [hprod]

theorem startTri_parameters (a b c u:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (habc:a+b+c=1)
    (hu:0≤u) (hu1:u<1) :
    let u₁:=startingAngleParameter a c u
    let u₂:=startingAngleParameter b c u
    let H:=startingAngleH u
    let H₁:=startingAngleH u₁
    let H₂:=startingAngleH u₂
    let U:=startTriU a b c u
    let V:=startTriV a b c u
    let U₀:=fractionU a b c
    let V₀:=fractionU₂ a b c
    0<U ∧ 0<V ∧ U*V<1 ∧
    weightedA U V^2=(weightedA U₀ V₀)^2*(H₁/H) ∧
    weightedB U V^2=(weightedB U₀ V₀)^2*(H₂/H) ∧
    dilationG U=dilationG U₀*H₁*H₂/H ∧
    startingRatio u₁*(weightedA U V)^2+startingRatio u₂*(weightedB U V)^2=startingRatio u := by
  let u₁:=startingAngleParameter a c u
  let u₂:=startingAngleParameter b c u
  let H:=startingAngleH u
  let H₁:=startingAngleH u₁
  let H₂:=startingAngleH u₂
  let U:=startTriU a b c u
  let V:=startTriV a b c u
  let U₀:=fractionU a b c
  let V₀:=fractionU₂ a b c
  let X:=startingTriangleX a u₁
  let Y:=startingTriangleX b u₂
  let Z:=startingTriangleX c u
  let D:=triDelta X Y Z
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  have h₁:=startingAngleParameter_lt_one a b c u ha hb hc habc hu hu1
  have h₂:=startingAngleParameter_lt_one b a c u hb ha hc (by linarith) hu hu1
  have hH:0<H:=startingAngleH_pos u hu hu1
  have hH₁:0<H₁:=startingAngleH_pos _ h₁.1 h₁.2
  have hH₂:0<H₂:=startingAngleH_pos _ h₂.1 h₂.2
  have hW:0<Real.sqrt (c*(1-c)):=Real.sqrt_pos.mpr (by positivity)
  have ht:=startingTriangle_weights a b c u ha hb hc habc hu hu1
  change 0<U ∧ 0<V ∧ U*V<1 ∧ weightedA U V^2=X/Z ∧ weightedB U V^2=Y/Z ∧
    startingRatio u₁*(weightedA U V)^2+startingRatio u₂*(weightedB U V)^2=startingRatio u at ht
  have hbase:=fractionWeights_exact a b c ha hb hc habc
  change 0<U₀ ∧ 0<V₀ ∧ U₀*V₀<1 ∧ (dilationG U₀)^2=(1-a)*(1-b)/c ∧
    weightedA U₀ V₀=fractionV a/fractionV c ∧ weightedB U₀ V₀=fractionV b/fractionV c at hbase
  have hv (x:ℝ) (hx:0<x) (hx1:x<1) : fractionV x^2=Real.sqrt (x*(1-x)):=Real.sq_sqrt (Real.sqrt_nonneg _)
  have hA:weightedA U V^2=(weightedA U₀ V₀)^2*(H₁/H):=by
    rw [ht.2.2.2.1,hbase.2.2.2.2.1,div_pow,hv a ha ha1,hv c hc hc1]
    change Real.sqrt (a*(1-a))*H₁/(Real.sqrt (c*(1-c))*H)=_
    ring
  have hB:weightedB U V^2=(weightedB U₀ V₀)^2*(H₂/H):=by
    rw [ht.2.2.2.2.1,hbase.2.2.2.2.2,div_pow,hv b hb hb1,hv c hc hc1]
    change Real.sqrt (b*(1-b))*H₂/(Real.sqrt (c*(1-c))*H)=_
    ring
  have hD:D=4*a*b*c*(1-u^2):=(startingTriangle_differences a b c u ha hb hc habc hu hu1).2.2.2
  have hpos:0<1-u^2:=by nlinarith
  have hDpos:0<D:=by rw [hD]; positivity
  have hGsq:dilationG U^2=4*X^2*Y^2/D:=by
    rw [dilationG_sq]
    change 1+((X^2+Y^2-Z^2)/Real.sqrt D)^2=_
    rw [div_pow,Real.sq_sqrt hDpos.le]
    field_simp [hDpos.ne']
    unfold D triDelta
    ring
  have hXsq:X^2=a*(1-a)*H₁^2:=by unfold X startingTriangleX; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hYsq:Y^2=b*(1-b)*H₂^2:=by unfold Y startingTriangleX; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hHsq:H^2=1-u^2:=Real.sq_sqrt hpos.le
  have hG:dilationG U=dilationG U₀*H₁*H₂/H:=by
    have he:dilationG U^2=(dilationG U₀*H₁*H₂/H)^2:=by
      rw [hGsq,hXsq,hYsq,hD,div_pow,mul_pow,mul_pow,hbase.2.2.2.1,hHsq]
      field_simp [hc.ne',hpos.ne']
    exact le_antisymm (le_of_sq_le_sq he.le (div_nonneg (mul_nonneg (mul_nonneg (dilationG_pos _).le hH₁.le) hH₂.le) hH.le)) (le_of_sq_le_sq he.ge (dilationG_pos U).le)
  exact ⟨ht.1,ht.2.1,ht.2.2.1,hA,hB,hG,ht.2.2.2.2.2⟩

end YangEvenCuts
