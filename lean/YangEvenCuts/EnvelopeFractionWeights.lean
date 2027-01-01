import YangEvenCuts.TensorPowerWedge
import YangEvenCuts.EnvelopeEntropy

namespace YangEvenCuts

noncomputable def fractionV (a:ℝ) := Real.sqrt (Real.sqrt (a*(1-a)))
noncomputable def fractionU (a b c:ℝ) := Real.sqrt (a*b/c)
noncomputable def fractionU₂ (a b c:ℝ) := Real.sqrt (b*c/a)

theorem fractionV_pos (a:ℝ) (ha:0<a) (ha1:a<1) : 0<fractionV a := by
  unfold fractionV
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (mul_pos ha (by linarith)))

theorem fractionV_four (a:ℝ) (ha:0<a) (ha1:a<1) : fractionV a^4=a*(1-a) := by
  unfold fractionV
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

theorem fractionWeights_exact (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (h:a+b+c=1) :
    let u:=fractionU a b c
    let v:=fractionU₂ a b c
    0<u ∧ 0<v ∧ u*v<1 ∧
      (dilationG u)^2=(1-a)*(1-b)/c ∧
      weightedA u v=fractionV a/fractionV c ∧
      weightedB u v=fractionV b/fractionV c := by
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  let X:=Real.sqrt (a*(1-a))
  let Y:=Real.sqrt (b*(1-b))
  let Z:=Real.sqrt (c*(1-c))
  have hX:0<X:=Real.sqrt_pos.2 (by positivity)
  have hY:0<Y:=Real.sqrt_pos.2 (by positivity)
  have hZ:0<Z:=Real.sqrt_pos.2 (by positivity)
  have hXs:X^2=a*(1-a):=Real.sq_sqrt (by positivity)
  have hYs:Y^2=b*(1-b):=Real.sq_sqrt (by positivity)
  have hZs:Z^2=c*(1-c):=Real.sq_sqrt (by positivity)
  have hh:=fraction_triangle_sq a b c ha hb hc h
  have ht₁:X^2+Y^2>Z^2:=by rw [hXs,hYs,hZs]; linarith [hh.1]
  have ht₂:Y^2+Z^2>X^2:=by rw [hXs,hYs,hZs]; linarith [hh.2.1]
  have ht₃:X^2+Z^2>Y^2:=by rw [hXs,hYs,hZs]; linarith [hh.2.2.1]
  have hD:triDelta X Y Z=4*a*b*c:=by unfold triDelta; rw [hXs,hYs,hZs]; exact hh.2.2.2
  have huv:=tri_weight_identities X Y Z hX hY hZ ht₁ ht₂ ht₃
  dsimp only at huv
  let u:=fractionU a b c
  let v:=fractionU₂ a b c
  have hu:0<u:=Real.sqrt_pos.2 (by positivity)
  have hv:0<v:=Real.sqrt_pos.2 (by positivity)
  have hus:u^2=a*b/c:=Real.sq_sqrt (by positivity)
  have hvs:v^2=b*c/a:=Real.sq_sqrt (by positivity)
  have hden: Real.sqrt (triDelta X Y Z)^2=4*a*b*c := by
    rw [hD,Real.sq_sqrt (by positivity)]
  have hn₁:X^2+Y^2-Z^2=2*a*b:=by rw [hXs,hYs,hZs,show c=1-a-b by linarith]; ring
  have hn₂:Y^2+Z^2-X^2=2*b*c:=by rw [hXs,hYs,hZs,show a=1-b-c by linarith]; ring
  have heu:(X^2+Y^2-Z^2)/Real.sqrt (triDelta X Y Z)=u := by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow,hn₁,hden,hus]
      field_simp
      <;> ring_nf <;> norm_num
  have hev:(Y^2+Z^2-X^2)/Real.sqrt (triDelta X Y Z)=v := by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow,hn₂,hden,hvs]
      field_simp
      <;> ring_nf <;> norm_num
  rw [heu,hev] at huv
  change 0<u ∧ 0<v ∧ u*v<1 ∧ (dilationG u)^2=(1-a)*(1-b)/c ∧
    weightedA u v=fractionV a/fractionV c ∧ weightedB u v=fractionV b/fractionV c
  refine ⟨hu,hv,huv.2.2.1,?_,?_,?_⟩
  · rw [dilationG_sq,hus]
    field_simp
    nlinarith only [h]
  · unfold weightedA
    change Real.sqrt (Real.sqrt (1+u^2)/Real.sqrt (1+v^2))=_
    rw [huv.2.2.2.2.1,Real.sqrt_div hX.le]
    rfl
  · unfold weightedB
    change Real.sqrt ((u+v)/Real.sqrt (1+v^2))=_
    rw [huv.2.2.2.2.2.1,Real.sqrt_div hY.le]
    rfl

end YangEvenCuts
