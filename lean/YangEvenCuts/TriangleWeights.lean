import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace YangEvenCuts

noncomputable def triDelta (X Y Z:ℝ) := 4*X^2*Y^2-(X^2+Y^2-Z^2)^2

theorem triDelta_pos (X Y Z:ℝ) (hX:0<X) (hY:0<Y) (hZ:0<Z)
    (h₁:X^2+Y^2>Z^2) (h₂:Y^2+Z^2>X^2) (h₃:X^2+Z^2>Y^2) :
    0<triDelta X Y Z := by
  have hp : (X^2+Y^2-Z^2)^2<4*X^2*Y^2 := by
    have hH : 0<X^2+Y^2-Z^2 := by linarith
    have hH₁ : X^2+Y^2-Z^2<2*X^2 := by linarith
    have hH₂ : X^2+Y^2-Z^2<2*Y^2 := by linarith
    have hh := mul_lt_mul hH₁ hH₂.le hH (by positivity : 0≤2*X^2)
    nlinarith only [hh]
  unfold triDelta
  linarith

theorem tri_weight_identities (X Y Z:ℝ) (hX:0<X) (hY:0<Y) (hZ:0<Z)
    (h₁:X^2+Y^2>Z^2) (h₂:Y^2+Z^2>X^2) (h₃:X^2+Z^2>Y^2) :
    let D := triDelta X Y Z
    let u := (X^2+Y^2-Z^2)/Real.sqrt D
    let v := (Y^2+Z^2-X^2)/Real.sqrt D
    let g := Real.sqrt (1+u^2)
    let h := Real.sqrt (1+v^2)
    0<u ∧ 0<v ∧ u*v<1 ∧
    1-u*v=2*Y^2*(X^2+Z^2-Y^2)/D ∧
    g/h=X/Z ∧ (u+v)/h=Y/Z ∧ g=2*X*Y/Real.sqrt D := by
  let D := triDelta X Y Z
  let u := (X^2+Y^2-Z^2)/Real.sqrt D
  let v := (Y^2+Z^2-X^2)/Real.sqrt D
  let g := Real.sqrt (1+u^2)
  let h := Real.sqrt (1+v^2)
  have hD : 0<D := triDelta_pos X Y Z hX hY hZ h₁ h₂ h₃
  have hDsq := Real.sq_sqrt hD.le
  have hDs := Real.sqrt_pos.2 hD
  have hu : 0<u := div_pos (by linarith) hDs
  have hv : 0<v := div_pos (by linarith) hDs
  have he : 1-u*v=2*Y^2*(X^2+Z^2-Y^2)/D := by
    unfold u v
    rw [div_mul_div_comm,← pow_two, hDsq]
    field_simp [hD.ne']
    unfold D triDelta
    ring
  have huv : u*v<1 := by
    have hh : 0<2*Y^2*(X^2+Z^2-Y^2)/D := by positivity
    linarith
  have hg : g=2*X*Y/Real.sqrt D := by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by positivity)
      have hgs : g^2=1+u^2 := Real.sq_sqrt (by positivity)
      have hgs' : (2*X*Y/Real.sqrt D)^2=1+u^2 := by
        unfold u
        rw [div_pow,div_pow,hDsq]
        field_simp [hD.ne']
        unfold D triDelta
        ring
      rw [hgs,hgs']
  have hh : h=2*Y*Z/Real.sqrt D := by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by positivity)
      have hhs : h^2=1+v^2 := Real.sq_sqrt (by positivity)
      have hhs' : (2*Y*Z/Real.sqrt D)^2=1+v^2 := by
        unfold v
        rw [div_pow,div_pow,hDsq]
        field_simp [hD.ne']
        unfold D triDelta
        ring
      rw [hhs,hhs']
  refine ⟨hu,hv,huv,he,?_,?_,hg⟩
  · change g/h=X/Z
    rw [hg,hh]
    field_simp [hDs.ne',hY.ne',hZ.ne']
  · change (u+v)/h=Y/Z
    rw [hh]
    unfold u v
    field_simp [hDs.ne',hY.ne',hZ.ne']
    ring

end YangEvenCuts
