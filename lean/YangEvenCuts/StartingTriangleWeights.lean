import YangEvenCuts.StartingTriangle
import YangEvenCuts.WeightedOverlapScalars

namespace YangEvenCuts

theorem startingAngleH_pos (u:ℝ) (hu:0≤u) (hu1:u<1) : 0<startingAngleH u := by
  unfold startingAngleH
  exact Real.sqrt_pos.mpr (by nlinarith)

theorem startingTriangleX_pos (a u:ℝ) (ha:0<a) (ha1:a<1) (hu:0≤u) (hu1:u<1) :
    0<startingTriangleX a u:=mul_pos (Real.sqrt_pos.mpr (by positivity)) (startingAngleH_pos u hu hu1)

theorem startingAngle_balance (a b c u:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (habc:a+b+c=1) :
    Real.sqrt (a*(1-a))*startingAngleParameter a c u+
      Real.sqrt (b*(1-b))*startingAngleParameter b c u=Real.sqrt (c*(1-c))*u := by
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  have h (z:ℝ) (hz:0<z) (hz1:z<1) :
      Real.sqrt (z*(1-z))*startingAngleParameter z c u=
        z*Real.sqrt (c/(1-c))*u := by
    unfold startingAngleParameter
    rw [show Real.sqrt (z*(1-z))*(u*Real.sqrt (z*c/((1-z)*(1-c))))=
      u*(Real.sqrt (z*(1-z))*Real.sqrt (z*c/((1-z)*(1-c)))) by ring,
      ← Real.sqrt_mul (by positivity)]
    have hs:z*(1-z)*(z*c/((1-z)*(1-c)))=z^2*(c/(1-c)):=by
      field_simp [ne_of_gt (sub_pos.mpr hz1),ne_of_gt (sub_pos.mpr hc1)]
    rw [hs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hz.le]
    ring
  rw [h a ha ha1,h b hb hb1,← add_mul,← add_mul,show a+b=1-c by linarith]
  have he:(1-c)*Real.sqrt (c/(1-c))=Real.sqrt (c*(1-c)):=by
    have hsq:((1-c)*Real.sqrt (c/(1-c)))^2=(Real.sqrt (c*(1-c)))^2:=by
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt (sub_pos.mpr hc1)]
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity)) (le_of_sq_le_sq hsq.ge (by positivity))
  rw [he]

theorem startingTriangle_weights (a b c u:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (habc:a+b+c=1)
    (hu:0≤u) (hu1:u<1) :
    let u₁:=startingAngleParameter a c u
    let u₂:=startingAngleParameter b c u
    let X:=startingTriangleX a u₁
    let Y:=startingTriangleX b u₂
    let Z:=startingTriangleX c u
    let D:=triDelta X Y Z
    let U:=(X^2+Y^2-Z^2)/Real.sqrt D
    let V:=(Y^2+Z^2-X^2)/Real.sqrt D
    0<U ∧ 0<V ∧ U*V<1 ∧
      weightedA U V ^2=X/Z ∧ weightedB U V ^2=Y/Z ∧
      (u₁/startingAngleH u₁)*(weightedA U V)^2+(u₂/startingAngleH u₂)*(weightedB U V)^2=u/startingAngleH u := by
  let u₁:=startingAngleParameter a c u
  let u₂:=startingAngleParameter b c u
  let X:=startingTriangleX a u₁
  let Y:=startingTriangleX b u₂
  let Z:=startingTriangleX c u
  let D:=triDelta X Y Z
  let U:=(X^2+Y^2-Z^2)/Real.sqrt D
  let V:=(Y^2+Z^2-X^2)/Real.sqrt D
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  have h₁:=startingAngleParameter_lt_one a b c u ha hb hc habc hu hu1
  have h₂:=startingAngleParameter_lt_one b a c u hb ha hc (by linarith) hu hu1
  have hX:0<X:=startingTriangleX_pos _ _ ha ha1 h₁.1 h₁.2
  have hY:0<Y:=startingTriangleX_pos _ _ hb hb1 h₂.1 h₂.2
  have hZ:0<Z:=startingTriangleX_pos _ _ hc hc1 hu hu1
  have hh:=startingTriangle_differences a b c u ha hb hc habc hu hu1
  change X^2+Y^2-Z^2=_ ∧ X^2+Z^2-Y^2=_ ∧ Y^2+Z^2-X^2=_ ∧ D=_ at hh
  have hpos:0<1-u^2:=by nlinarith
  have hT:=tri_weight_identities X Y Z hX hY hZ
    (by linarith [hh.1,show 0<2*a*b*(1+u^2*c/(1-c)) by positivity])
    (by linarith [hh.2.2.1,show 0<2*b*c*(1-u^2) by positivity])
    (by linarith [hh.2.1,show 0<2*a*c*(1-u^2) by positivity])
  have hA:weightedA U V^2=X/Z:=by rw [weightedA,Real.sq_sqrt (div_nonneg (dilationG_pos U).le (dilationH_pos V).le)]; exact hT.2.2.2.2.1
  have hB:weightedB U V^2=Y/Z:=by
    rw [weightedB,Real.sq_sqrt (div_nonneg (add_nonneg hT.1.le hT.2.1.le) (dilationH_pos V).le)]
    exact hT.2.2.2.2.2.1
  refine ⟨hT.1,hT.2.1,hT.2.2.1,hA,hB,?_⟩
  rw [hA,hB]
  have hH₁:=startingAngleH_pos u₁ h₁.1 h₁.2
  have hH₂:=startingAngleH_pos u₂ h₂.1 h₂.2
  have hH:=startingAngleH_pos u hu hu1
  change u₁/startingAngleH u₁*(Real.sqrt (a*(1-a))*startingAngleH u₁/(Real.sqrt (c*(1-c))*startingAngleH u))+
    u₂/startingAngleH u₂*(Real.sqrt (b*(1-b))*startingAngleH u₂/(Real.sqrt (c*(1-c))*startingAngleH u))=u/startingAngleH u
  have hW:0<Real.sqrt (c*(1-c)):=Real.sqrt_pos.mpr (by positivity)
  calc
    _ = (Real.sqrt (a*(1-a))*u₁+Real.sqrt (b*(1-b))*u₂)/(Real.sqrt (c*(1-c))*startingAngleH u) := by
      field_simp [hH₁.ne',hH₂.ne',hH.ne',hW.ne']
    _ = _ := by rw [startingAngle_balance a b c u ha hb hc habc]; field_simp [hH.ne',hW.ne']

end YangEvenCuts
