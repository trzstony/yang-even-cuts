import YangEvenCuts.RigiditySeparatedContradiction
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_deficit_rate (r s t:ℕ) (hn:n=r+s+t) (X E y z:PlaneFock n)
    (hX:sectorPairedSupport r X) (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hX1:‖X‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1) (a:ℝ) (ha:1/2≤a) (ha1:a≤1)
    (hsq:a^2+‖E‖^2=1)
    (Hmax:Real.sqrt (yang r s t)≤(Inner.inner ℂ z (wedgeFock ((a:ℂ) • X+E) y)).re)
    (Hρ:maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t)≤2):
    0≤1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)∧
    1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)≤4*‖E‖:=by
  let Δ:=1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)
  have Hneed:=rigidity_separated_need_physical r s t hn X E y z hX he hy hz hX1 hy1 hz1 a (by linarith) ha1 hsq Hmax
  dsimp only at Hneed
  have Hbound:=rigidityActual_bound r s t hn E y (rigidityDual z) he hy (rigidityDual_grade z t (r+s) (by omega) hz)
  rw [←rigidityInner_volume (r+s) E y z hz,rigidityDual_norm,hy1,hz1,mul_one,mul_one] at Hbound
  have H1:=div_le_div_of_nonneg_right Hbound (Real.sqrt_nonneg (yang r s t))
  rw [mul_comm (maxVolume _ _ _ _) ‖E‖,mul_div_assoc] at H1
  have H2:=mul_le_mul_of_nonneg_left Hρ (norm_nonneg E)
  have H3:=Hneed.2.trans (H1.trans H2)
  change 0≤Δ ∧ Δ≤4*‖E‖
  refine ⟨Hneed.1,?_⟩
  have H4:=mul_le_mul_of_nonneg_right ha Hneed.1
  nlinarith only [H3,H4,sq_nonneg ‖E‖]

end YangEvenCuts
