import YangEvenCuts.RigidityComparableContradiction
import YangEvenCuts.RigidityExtendMaps
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityVolume_smul₁ (a:ℂ) (x y z:PlaneFock n):fullVolume (a • x) y z=a*fullVolume x y z:=by
  change wedgeFock (wedgeFock (a • x) y) z Finset.univ=_
  rw [wedgeFock_smul_left,wedgeFock_smul_left,PiLp.smul_apply,smul_eq_mul]
  rfl

theorem rigidityVolume_add₁ (x y z w:PlaneFock n):fullVolume (x+y) z w=fullVolume x z w+fullVolume y z w:=by
  change wedgeFock (wedgeFock (x+y) z) w Finset.univ=_
  rw [show wedgeFock (x+y) z=wedgeFock x z+wedgeFock y z from (wedgeFockLeft z).map_add _ _,
    show wedgeFock (wedgeFock x z+wedgeFock y z) w=wedgeFock (wedgeFock x z) w+wedgeFock (wedgeFock y z) w from (wedgeFockLeft w).map_add _ _,PiLp.add_apply]
  rfl

theorem rigidityA_le_one (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0≤c):rigidityA a b c≤1:=by
  unfold rigidityA
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Real.sq_sqrt (by positivity),one_pow]
  apply (div_le_one (by positivity)).mpr
  nlinarith only [mul_nonneg ha.le hc,mul_nonneg hb.le hc,sq_nonneg c]

theorem rigidityPairCost_eq_A (c a b:ℕ):
    Real.sqrt (rigidityPairCost c a b)=rigidityA ((a:ℝ)+1) ((b:ℝ)+1) c:=by
  unfold rigidityPairCost rigidityA
  congr 1
  ring

theorem rigidity_reference_perturb (c a b:ℕ) (hn:n=c+a+b)
    (R P x z:PlaneFock n) (hR:sectorGradeSupport c R) (hP:sectorGradeSupport c P)
    (hx:sectorGradeSupport a x) (hz:sectorGradeSupport b z)
    (ξ:ℂ) (hξ:‖ξ‖=1) (e B ρ:ℝ) (he:0≤e) (hB:0≤B) (hρ:0≤ρ)
    (hclose:‖P-ξ • R‖≤e) (hmax:maxVolume (2*n) (2*c) (2*a) (2*b)=ρ*Real.sqrt (yang c a b))
    (H:‖fullVolume R x z‖^2≤yang c a b*B*(‖x‖^2*‖z‖^2)):
    ‖fullVolume P x z‖≤Real.sqrt (yang c a b)*(Real.sqrt B+ρ*e)*‖x‖*‖z‖:=by
  let D:=Real.sqrt (yang c a b)
  have HR:‖fullVolume R x z‖≤D*Real.sqrt B*‖x‖*‖z‖:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hB,show D^2=yang c a b from Real.sq_sqrt (yang_pos _ _ _).le]
    exact H.trans_eq (by ring)
  have Hdiff:=rigidityActual_bound c a b hn (P-ξ • R) x z (rigidityGrade_sub c _ _ hP (rigidityGrade_smul c ξ R hR)) hx hz
  rw [hmax] at Hdiff
  have Hdiff':‖fullVolume (P-ξ • R) x z‖≤ρ*D*e*‖x‖*‖z‖:=
    Hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hclose (by positivity)) (norm_nonneg _)) (norm_nonneg _))
  conv_lhs => rw [show P=(P-ξ • R)+ξ • R by abel,rigidityVolume_add₁,rigidityVolume_smul₁]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hξ,one_mul]
  exact (add_le_add Hdiff' HR).trans_eq (by ring)

theorem rigidity_reference_sqrt_add (c a b:ℕ) (δ:ℝ) (hδ:0≤δ):
    Real.sqrt (rigidityPairCost c a b+δ)≤Real.sqrt (rigidityPairCost c a b)+Real.sqrt δ:=by
  have H:0≤rigidityPairCost c a b:=by unfold rigidityPairCost; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [Real.sq_sqrt H,Real.sq_sqrt hδ,Real.sqrt_nonneg (rigidityPairCost c a b),Real.sqrt_nonneg δ]

theorem rigidity_reference_sqrt_mul (c a b:ℕ) (δ:ℝ) (hδ:0≤δ):
    Real.sqrt (rigidityPairCost c a b*(1+δ))≤Real.sqrt (rigidityPairCost c a b)+Real.sqrt δ:=by
  have hA:Real.sqrt (rigidityPairCost c a b)≤1:=by
    rw [rigidityPairCost_eq_A]
    exact rigidityA_le_one _ _ _ (by positivity) (by positivity) (by positivity)
  have H:0≤rigidityPairCost c a b:=by unfold rigidityPairCost; positivity
  rw [Real.sqrt_mul H]
  have H2:Real.sqrt (1+δ)≤1+Real.sqrt δ:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.sq_sqrt hδ,Real.sqrt_nonneg δ]
  calc
    _≤Real.sqrt (rigidityPairCost c a b)*(1+Real.sqrt δ):=mul_le_mul_of_nonneg_left H2 (Real.sqrt_nonneg _)
    _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg δ)]

end YangEvenCuts
