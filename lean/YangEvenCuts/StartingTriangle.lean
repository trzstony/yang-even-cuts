import YangEvenCuts.TriangleWeights
import YangEvenCuts.EnvelopeFractionWeights

namespace YangEvenCuts

noncomputable def startingAngleParameter (a c u:ℝ) := u*Real.sqrt (a*c/((1-a)*(1-c)))
noncomputable def startingAngleH (u:ℝ) := Real.sqrt (1-u^2)
noncomputable def startingTriangleX (a u:ℝ) := Real.sqrt (a*(1-a))*startingAngleH u

theorem startingAngleParameter_sq (a c u:ℝ) (ha:0<a) (hc:0<c) (ha1:a<1) (hc1:c<1) :
    startingAngleParameter a c u ^2=u^2*a*c/((1-a)*(1-c)) := by
  unfold startingAngleParameter
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem startingAngleParameter_lt_one (a b c u:ℝ) (ha:0<a) (hb:0<b) (hc:0<c)
    (habc:a+b+c=1) (hu:0≤u) (hu1:u<1) :
    0≤startingAngleParameter a c u ∧ startingAngleParameter a c u<1 := by
  have ha1:a<1:=by linarith
  have hc1:c<1:=by linarith
  have hd:0<(1-a)*(1-c):=by positivity
  have hh: a*c< (1-a)*(1-c):=by nlinarith
  have hq:a*c/((1-a)*(1-c))<1:=(div_lt_one hd).mpr hh
  have hs:Real.sqrt (a*c/((1-a)*(1-c)))<1:=by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa using hq
  refine ⟨mul_nonneg hu (Real.sqrt_nonneg _),?_⟩
  unfold startingAngleParameter
  nlinarith [mul_nonneg hu (Real.sqrt_nonneg (a*c/((1-a)*(1-c)))),
    mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hs)]

theorem startingTriangleX_sq (a u:ℝ) (ha:0<a) (ha1:a<1) (hu:0≤u) (hu1:u<1) :
    startingTriangleX a u ^2=a*(1-a)*(1-u^2) := by
  have hp:0≤1-u^2:=by nlinarith
  unfold startingTriangleX startingAngleH
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hp]

theorem startingTriangle_differences (a b c u:ℝ) (ha:0<a) (hb:0<b) (hc:0<c)
    (habc:a+b+c=1) (hu:0≤u) (hu1:u<1) :
    let u₁:=startingAngleParameter a c u
    let u₂:=startingAngleParameter b c u
    let X:=startingTriangleX a u₁
    let Y:=startingTriangleX b u₂
    let Z:=startingTriangleX c u
    X^2+Y^2-Z^2=2*a*b*(1+u^2*c/(1-c)) ∧
      X^2+Z^2-Y^2=2*a*c*(1-u^2) ∧
      Y^2+Z^2-X^2=2*b*c*(1-u^2) ∧
      triDelta X Y Z=4*a*b*c*(1-u^2) := by
  let u₁:=startingAngleParameter a c u
  let u₂:=startingAngleParameter b c u
  let X:=startingTriangleX a u₁
  let Y:=startingTriangleX b u₂
  let Z:=startingTriangleX c u
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  have h₁:=startingAngleParameter_lt_one a b c u ha hb hc habc hu hu1
  have h₂:=startingAngleParameter_lt_one b a c u hb ha hc (by linarith) hu hu1
  have hX:X^2=a*(1-a)-u^2*a^2*c/(1-c):=by
    rw [startingTriangleX_sq _ _ ha ha1 h₁.1 h₁.2,startingAngleParameter_sq _ _ _ ha hc ha1 hc1]
    field_simp [ne_of_gt (sub_pos.mpr ha1),ne_of_gt (sub_pos.mpr hc1)]
  have hY:Y^2=b*(1-b)-u^2*b^2*c/(1-c):=by
    rw [startingTriangleX_sq _ _ hb hb1 h₂.1 h₂.2,startingAngleParameter_sq _ _ _ hb hc hb1 hc1]
    field_simp [ne_of_gt (sub_pos.mpr hb1),ne_of_gt (sub_pos.mpr hc1)]
  have hZ:Z^2=c*(1-c)*(1-u^2):=startingTriangleX_sq _ _ hc hc1 hu hu1
  change X^2+Y^2-Z^2=_ ∧ X^2+Z^2-Y^2=_ ∧ Y^2+Z^2-X^2=_ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    try unfold triDelta
    rw [hX,hY,hZ]
    have hne:1-c≠0:=ne_of_gt (sub_pos.mpr hc1)
    field_simp [hne]
    rw [show c=1-a-b by linarith]
    ring
end YangEvenCuts
