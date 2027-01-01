import YangEvenCuts.RigidityQuadraticImproved
import YangEvenCuts.RigidityComparableScalar
import YangEvenCuts.TransportVolumeBound
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityGrade_fixed (p:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    gradeProject (2*n) (2*p) x=x:=by
  ext S
  rw [gradeProject_apply]
  by_cases H:S.card=2*p
  · simp [H]
  · have h0:x S=0:=by by_contra H'; exact H (hx S H')
    simp [H,h0]

theorem rigidityActual_bound (r s t:ℕ) (hn:n=r+s+t) (x y z:PlaneFock n)
    (hx:sectorGradeSupport r x) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport t z):
    ‖fullVolume x y z‖≤maxVolume (2*n) (2*r) (2*s) (2*t)*‖x‖*‖y‖*‖z‖:=
  transport_volume_grade_bound (by omega) (by omega) (by omega) x y z
    (rigidityGrade_fixed r x hx) (rigidityGrade_fixed s y hy) (rigidityGrade_fixed t z hz)

theorem rigidityVolume_one_off (a b:ℕ) (x y z:PlaneFock n)
    (hx:sectorPairedSupport a x) (hy:sectorPairedSupport b y)
    (hz:∀ I:Finset (Fin n),z (pairCoords I)=0):
    fullVolume x y z=0:=by
  change wedgeFock (wedgeFock x y) z Finset.univ=0
  rw [wedgeFock_top_coeff]
  apply Finset.sum_eq_zero
  intro S hS
  by_cases h:wedgeFock x y S=0
  · simp [h]
  obtain ⟨I,_,rfl⟩:=sectorPairedSupport_mul a b x y hx hy _ h
  rw [rigidityPair_complement,hz,mul_zero]

theorem rigidityVolume_expand (r s t:ℕ) (P1 P2 P3 E1 E2 E3:PlaneFock n)
    (hp1:sectorPairedSupport r P1) (hp2:sectorPairedSupport s P2) (hp3:sectorPairedSupport t P3)
    (he1:sectorGradeSupport r E1) (he2:sectorGradeSupport s E2) (he3:sectorGradeSupport t E3)
    (ho1:∀ I:Finset (Fin n),E1 (pairCoords I)=0)
    (ho2:∀ I:Finset (Fin n),E2 (pairCoords I)=0)
    (ho3:∀ I:Finset (Fin n),E3 (pairCoords I)=0):
    fullVolume (P1+E1) (P2+E2) (P3+E3)=fullVolume P1 P2 P3+
      fullVolume E1 E2 P3+fullVolume E1 P2 E3+fullVolume P1 E2 E3+fullVolume E1 E2 E3:=by
  have H1:fullVolume E1 P2 P3=0:=by
    rw [sector_fullVolume_swap12 _ _ _ (sectorGradeSupport_even r E1 he1),
      sector_fullVolume_swap23 _ _ _ (sectorGradeSupport_even r E1 he1)]
    exact rigidityVolume_one_off s t P2 P3 E1 hp2 hp3 ho1
  have H2:fullVolume P1 E2 P3=0:=by
    rw [sector_fullVolume_swap23 _ _ _ (sectorGradeSupport_even s E2 he2)]
    exact rigidityVolume_one_off r t P1 P3 E2 hp1 hp3 ho2
  have H3:=rigidityVolume_one_off r s P1 P2 E3 hp1 hp2 ho3
  have add1 (x y z w:PlaneFock n):fullVolume (x+y) z w=fullVolume x z w+fullVolume y z w:=by
    change wedgeFock (wedgeFock (x+y) z) w Finset.univ=_
    rw [show wedgeFock (x+y) z=wedgeFock x z+wedgeFock y z from (wedgeFockLeft z).map_add x y,
      show wedgeFock (wedgeFock x z+wedgeFock y z) w=wedgeFock (wedgeFock x z) w+wedgeFock (wedgeFock y z) w from (wedgeFockLeft w).map_add _ _,PiLp.add_apply]
    rfl
  have add2 (x y z w:PlaneFock n):fullVolume x (y+z) w=fullVolume x y w+fullVolume x z w:=by
    change wedgeFock (wedgeFock x (y+z)) w Finset.univ=_
    rw [show wedgeFock x (y+z)=wedgeFock x y+wedgeFock x z from (wedgeFockRight x).map_add y z,
      show wedgeFock (wedgeFock x y+wedgeFock x z) w=wedgeFock (wedgeFock x y) w+wedgeFock (wedgeFock x z) w from (wedgeFockLeft w).map_add _ _,PiLp.add_apply]
    rfl
  have add3 (x y z w:PlaneFock n):fullVolume x y (z+w)=fullVolume x y z+fullVolume x y w:=by
    change wedgeFock (wedgeFock x y) (z+w) Finset.univ=_
    rw [show wedgeFock (wedgeFock x y) (z+w)=wedgeFock (wedgeFock x y) z+wedgeFock (wedgeFock x y) w from (wedgeFockRight (wedgeFock x y)).map_add z w,PiLp.add_apply]
    rfl
  simp only [add1,add2,add3,H1,H2,H3,add_zero,zero_add]
  ring

theorem rigidityComparable_product (h1 h2 h3:ℝ) (h1n:0≤h1) (h2n:0≤h2) (h3n:0≤h3)
    (h1u:h1≤1) (h2u:h2≤1) (h3u:h3≤1):
    let H:=h1^2+h2^2+h3^2
    Real.sqrt (1-h1^2)*Real.sqrt (1-h2^2)*Real.sqrt (1-h3^2)≤1-H/2+H^2/4:=by
  have hs (h:ℝ) (h0:0≤h) (h1:h≤1):Real.sqrt (1-h^2)≤1-h^2/2:=by
    have hh:1-h^2/2≥0:=by nlinarith
    apply le_of_sq_le_sq _ hh
    rw [Real.sq_sqrt (by nlinarith :0≤1-h^2)]
    nlinarith [sq_nonneg (h^2)]
  have hpos (h:ℝ) (h0:0≤h) (h1:h≤1):0≤1-h^2/2:=by nlinarith
  have H:=mul_le_mul_of_nonneg_right
    (mul_le_mul (hs h1 h1n h1u) (hs h2 h2n h2u) (Real.sqrt_nonneg _) (hpos h1 h1n h1u)) (Real.sqrt_nonneg (1-h3^2))
  have H':=mul_le_mul_of_nonneg_left (hs h3 h3n h3u) (mul_nonneg (hpos h1 h1n h1u) (hpos h2 h2n h2u))
  refine (H.trans H').trans ?_
  nlinarith only [mul_nonneg (sq_nonneg h1) (mul_nonneg (sq_nonneg h2) (sq_nonneg h3)),sq_nonneg (h1^2),sq_nonneg (h2^2),sq_nonneg (h3^2),
    mul_nonneg (sq_nonneg h1) (sq_nonneg h2),mul_nonneg (sq_nonneg h1) (sq_nonneg h3),mul_nonneg (sq_nonneg h2) (sq_nonneg h3)]

end YangEvenCuts
