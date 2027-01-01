import YangEvenCuts.InverseReturnBound
import YangEvenCuts.InverseAttenuation
import YangEvenCuts.StartingStateProduct
import YangEvenCuts.FractionMerge
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem inverseTriangle_exchange (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (hs:a+b+c=1)
    (x g:PlaneFock n) (hx:IsEvenFock x):
    inverseL (fractionU a b c) (fractionU₂ a b c) x g =
      inverseL (fractionU b a c) (fractionU₂ b a c) g x:=by
  have h:=fractionWeights_exact a b c ha hb hc hs
  have h':=fractionWeights_exact b a c hb ha hc (by linarith)
  dsimp only at h h'
  unfold inverseL
  rw [h.2.2.2.2.1,h.2.2.2.2.2,h'.2.2.2.2.1,h'.2.2.2.2.2,
      wedgeFock_even_comm_all _ _ (fockD_even _ _ hx)]
  rw [show fractionU a b c=fractionU b a c by unfold fractionU; rw [mul_comm a b]]

theorem inverseTriangle_angle (a b c:ℝ) (ha:0<a) (hab:a≤b) (hbc:b≤c) (hs:a+b+c=1):
    let ell:=a/b
    let θ:=inverseAngle (ell/c)
    0<θ ∧ θ<Real.pi/2 ∧ Real.cos θ/Real.sin θ=fractionU₂ a b c ∧
      Real.sin θ^2=ell/(ell+c) ∧ 1/4≤Real.cos θ^2 ∧
      min (Real.sin θ^2) (Real.cos θ^2)≤3*ell:=by
  let ell:=a/b
  let θ:=inverseAngle (ell/c)
  have hb:0<b:=ha.trans_le hab
  have hc:0<c:=hb.trans_le hbc
  have hl:0<ell:=div_pos ha hb
  have hl1:ell≤1:=(div_le_one hb).2 hab
  have hc3:1/3≤c:=by linarith
  have hz:0<ell/c:=div_pos hl hc
  have hθ:0<θ:=by
    unfold θ inverseAngle
    exact Real.arctan_pos.mpr (Real.sqrt_pos.2 hz)
  have hπ:θ<Real.pi/2:=Real.arctan_lt_pi_div_two _
  have hcos:=inverseAngle_cos (ell/c) hz.le
  have hsin:=inverseAngle_sin (ell/c) hz.le
  change Real.cos θ=1/Real.sqrt (1+ell/c) at hcos
  change Real.sin θ=Real.sqrt (ell/c)/Real.sqrt (1+ell/c) at hsin
  have hsin2:Real.sin θ^2=ell/(ell+c):=by
    rw [hsin,div_pow,Real.sq_sqrt hz.le,Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  have hcos2:Real.cos θ^2=c/(ell+c):=by
    rw [hcos,div_pow,Real.sq_sqrt (by positivity),one_pow]
    field_simp
    <;> ring
  have hv:Real.cos θ/Real.sin θ=fractionU₂ a b c:=by
    rw [hcos,hsin,div_div_div_cancel_right₀ (Real.sqrt_pos.2 (by positivity:0<1+ell/c)).ne']
    unfold fractionU₂
    rw [one_div,←Real.sqrt_inv]
    congr 1
    unfold ell
    field_simp
  refine ⟨hθ,hπ,hv,hsin2,?_,?_⟩
  · rw [hcos2]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  · apply (min_le_left _ _).trans
    rw [hsin2]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg hl.le (show 0≤3*c-1 by linarith),sq_nonneg ell]

end YangEvenCuts
