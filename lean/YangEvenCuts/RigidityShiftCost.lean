import YangEvenCuts.RigidityWeightedLoss
import YangEvenCuts.SectorThreeEndpoint
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityDual_involution (p:ℕ) (z:PlaneFock n) (hz:sectorGradeSupport p z):rigidityDual (rigidityDual z)=z:=by
  ext I
  rw [rigidityDual_apply,rigidityDual_apply]
  have hc:Finset.univ\(Finset.univ\I)=I:=by ext i; simp
  rw [hc,star_mul,star_star,star_shuffleSign]
  by_cases h:z I=0
  · simp [h]
  · have hI:=hz I h
    have hsign:=shuffleSign_swap_mul I (Finset.univ\I) Finset.disjoint_sdiff
    rw [hI,show 2*p*(Finset.univ\I).card=2*(p*(Finset.univ\I).card) by ring,pow_mul] at hsign
    norm_num at hsign
    calc
      _= (shuffleSign I (Finset.univ\I)*shuffleSign (Finset.univ\I) I)*z I:=by ring
      _=_:=by rw [hsign,one_mul]

theorem rigidityDual_index (k:ℕ) (z:PlaneFock n):rigidityDual (rigidityIndex k z)=rigidityIndex k (rigidityDual z):=by
  ext I
  rw [rigidityDual_apply,rigidityIndex_apply,rigidityIndex_apply,rigidityDual_apply,rigiditySingles_complement_card]
  split_ifs <;> simp

theorem rigidityInner_volume (p:ℕ) (x y z:PlaneFock n) (hz:sectorGradeSupport p z):
    Inner.inner ℂ z (wedgeFock x y)=fullVolume x y (rigidityDual z):=by
  rw [←rigidityDual_volume,rigidityDual_involution p z hz]

theorem rigidity_shift_nonzero (r s j k l:ℕ) (x y z:PlaneFock n)
    (hx:sectorGradeSupport r x) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (h1:sectorSinglesDegree j x) (h2:sectorSinglesDegree k y) (h3:sectorSinglesDegree l z)
    (H:Inner.inner ℂ z (wedgeFock x y)≠0):
    j≤k+l∧k≤j+l∧l≤j+k:=by
  rw [rigidityInner_volume (r+s) x y z hz] at H
  obtain ⟨A,B,C,hAB,hAC,hBC,hcover,hA,hB,hC⟩:=sector_fullVolume_partition_nonzero x y (rigidityDual z) H
  exact (sectorThree_counts A B C hAB hAC hBC hcover j k l (h1 A hA) (h2 B hB) (rigidityDual_singles z l h3 C hC)).2.2.2

theorem rigidity_shift_cost (r s t j k l:ℕ) (hn:n=r+s+t) (hrs:r≤s) (hst:s≤t) (hs:0<s) (hj:0<j)
    (x y z:PlaneFock n) (hx:sectorGradeSupport r x) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (h1:sectorSinglesDegree j x) (h2:sectorSinglesDegree k y) (h3:sectorSinglesDegree l z):
    ‖Inner.inner ℂ z (wedgeFock x y)‖/Real.sqrt (yang r s t)≤
      (Real.sqrt (768*Real.exp 3)*Real.sqrt ((r:ℝ)/(s:ℝ)*((k:ℝ)+j)/(j:ℝ)))^j*‖x‖*‖y‖*‖z‖:=by
  have H:=sectorThree_sharp_order r s t j k l hn hrs hst hs hj x y (rigidityDual z) hx hy h1 h2 (rigidityDual_singles z l h3)
  rw [←rigidityInner_volume (r+s) x y z hz,rigidityDual_norm] at H
  have hD:=Real.sqrt_pos.2 (yang_pos r s t)
  rw [div_le_iff₀ hD]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (yang_pos _ _ _).le,←pow_mul,Nat.mul_comm j 2,pow_mul _ 2 j,mul_pow,
      Real.sq_sqrt (by positivity :0≤768*Real.exp 3),Real.sq_sqrt (by positivity :0≤(r:ℝ)/(s:ℝ)*((k:ℝ)+j)/(j:ℝ))]
  refine H.trans_eq ?_
  rw [show 768*Real.exp 3*(r:ℝ)*((k:ℝ)+j)/((s:ℝ)*(j:ℝ))=(768*Real.exp 3)*((r:ℝ)/(s:ℝ)*((k:ℝ)+j)/(j:ℝ)) by ring]
  ring

end YangEvenCuts
