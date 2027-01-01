import YangEvenCuts.RigidityShiftCost
import YangEvenCuts.RigidityTail
import YangEvenCuts.RigiditySplit
import YangEvenCuts.RigiditySeparatedScalar
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_paired_inner_bound (r s t:ℕ) (hn:n=r+s+t) (X y z:PlaneFock n)
    (hX:sectorPairedSupport r X) (hy:sectorGradeSupport s y)
    (hX1:‖X‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1):
    ‖Inner.inner ℂ z (wedgeFock X y)‖≤Real.sqrt (yang r s t):=by
  have H:=sector_paired_arbitrary r s t hn X y hX hy
  rw [hX1,hy1] at H
  have H1:‖wedgeFock X y‖≤Real.sqrt (yang r s t):=by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (yang_pos _ _ _).le]
    simpa using H
  have H2:=norm_inner_le_norm (𝕜:=ℂ) z (wedgeFock X y)
  rw [hz1,one_mul] at H2
  exact H2.trans H1

theorem rigidity_separated_need_physical (r s t:ℕ) (hn:n=r+s+t) (X E y z:PlaneFock n)
    (hX:sectorPairedSupport r X) (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y)
    (hz:sectorGradeSupport (r+s) z) (hX1:‖X‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (a:ℝ) (ha:0≤a) (ha1:a≤1) (hsq:a^2+‖E‖^2=1)
    (H:Real.sqrt (yang r s t)≤(Inner.inner ℂ z (wedgeFock ((a:ℂ) • X+E) y)).re):
    let Δ:=1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)
    0≤Δ ∧ ‖E‖^2/2+a*Δ≤‖Inner.inner ℂ z (wedgeFock E y)‖/Real.sqrt (yang r s t):=by
  dsimp only
  have hd:=Real.sqrt_pos.2 (yang_pos r s t)
  have Hb:=(Complex.re_le_norm (Inner.inner ℂ z (wedgeFock X y))).trans
    (rigidity_paired_inner_bound r s t hn X y z hX hy hX1 hy1 hz1)
  have hΔ:0≤1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t):=by
    exact sub_nonneg.mpr ((div_le_one hd).mpr Hb)
  refine ⟨hΔ,rigidity_need a ‖E‖ _ _ ha ha1 hΔ hsq ?_⟩
  have H1:‖Inner.inner ℂ z (wedgeFock E y)‖≥(Inner.inner ℂ z (wedgeFock E y)).re:=Complex.re_le_norm _
  change Real.sqrt (yang r s t)≤(Inner.inner ℂ z ((wedgeFockLeft y) ((a:ℂ) • X+E))).re at H
  rw [map_add,map_smul,inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  change Real.sqrt (yang r s t)≤a*(Inner.inner ℂ z (wedgeFock X y)).re+(Inner.inner ℂ z (wedgeFock E y)).re at H
  rw [sub_sub_cancel]
  have H2:Real.sqrt (yang r s t)≤a*(Inner.inner ℂ z (wedgeFock X y)).re+‖Inner.inner ℂ z (wedgeFock E y)‖:=by linarith
  have H3:=div_le_div_of_nonneg_right H2 hd.le
  rw [div_self hd.ne',add_div,mul_div_assoc] at H3
  exact H3

theorem rigidity_tail_physical (r s t m L:ℕ) (hn:n=r+s+t) (hm:r+s<m)
    (lam Δ:ℝ) (hlam:0≤lam) (hw:0<min 1 (lam*(L:ℝ)))
    (E y z:PlaneFock n) (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (H:(1/9:ℝ)*(∑ k∈Finset.range m,min 1 (lam*(k:ℝ))*(‖rigidityIndex k y‖^2+‖rigidityIndex k z‖^2))≤2*Δ):
    ‖Inner.inner ℂ (rigidityTail L z) (wedgeFock E (rigidityTail L y))‖≤
      maxVolume (2*n) (2*r) (2*s) (2*t)*‖E‖*(9*Δ/min 1 (lam*(L:ℝ))):=by
  have H1:=rigidityTail_weight s m L (by omega) lam hlam y hy
  have H2:=rigidityTail_weight (r+s) m L hm lam hlam z hz
  simp only [mul_add,Finset.sum_add_distrib] at H
  have H3:min 1 (lam*(L:ℝ))*(‖rigidityTail L y‖^2+‖rigidityTail L z‖^2)≤18*Δ:=by nlinarith only [H,H1,H2]
  have H4:=rigidity_tail_product _ Δ _ _ hw (norm_nonneg _) (norm_nonneg _) H3
  rw [rigidityInner_volume (r+s) _ _ _ (rigidityTail_grade (r+s) L z hz)]
  have HA:=rigidityActual_bound r s t hn E (rigidityTail L y) (rigidityDual (rigidityTail L z)) he
      (rigidityTail_grade s L y hy) (rigidityDual_grade _ t (r+s) (by omega) (rigidityTail_grade (r+s) L z hz))
  rw [rigidityDual_norm] at HA
  refine HA.trans ?_
  rw [mul_assoc (maxVolume _ _ _ _ * ‖E‖)]
  exact mul_le_mul_of_nonneg_left H4 (mul_nonneg (maxVolume_nonneg (by omega) (by omega) (by omega)) (norm_nonneg _))

end YangEvenCuts
