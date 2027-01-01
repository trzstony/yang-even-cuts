import YangEvenCuts.RigidityLowDecompose
import YangEvenCuts.RigidityZeroLoss
import YangEvenCuts.RigidityOneError
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def rigidityLowCost (r s t m j L:ℕ) (E y z:PlaneFock n):ℝ:=
  ∑ i∈rigidityLowBand m j L,‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock (rigidityIndex j E) (rigidityIndex i.1 y))‖/Real.sqrt (yang r s t)

theorem rigidity_total_cost (r s t m L:ℕ) (hr:0<r) (hm:r+s<m) (E y z:PlaneFock n)
    (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hoff:∀ I:Finset (Fin n),E (pairCoords I)=0):
    ‖Inner.inner ℂ z (wedgeFock E y)‖/Real.sqrt (yang r s t)≤
      ‖Inner.inner ℂ (rigidityTail L z) (wedgeFock E (rigidityTail L y))‖/Real.sqrt (yang r s t)+
      rigidityLowCost r s t m 1 L E y z+∑ j∈Finset.range (r-1),rigidityLowCost r s t m (j+2) L E y z:=by
  rw [rigidityInner_total_decompose r s m L hm E y z he hy hz hoff]
  let D:=Real.sqrt (yang r s t)
  have hD:0<D:=Real.sqrt_pos.2 (yang_pos _ _ _)
  let F:=fun j:ℕ=>∑ i∈rigidityLowBand m (j+1) L,Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock (rigidityIndex (j+1) E) (rigidityIndex i.1 y))
  let U:=Inner.inner ℂ (rigidityTail L z) (wedgeFock E (rigidityTail L y))
  change ‖U+∑ j∈Finset.range r,F j‖/D≤_
  have HB:‖∑ j∈Finset.range r,F j‖≤∑ j∈Finset.range r,∑ i∈rigidityLowBand m (j+1) L,
      ‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock (rigidityIndex (j+1) E) (rigidityIndex i.1 y))‖:=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj=>norm_sum_le _ _))
  calc
    _≤(‖U‖+∑ j∈Finset.range r,∑ i∈rigidityLowBand m (j+1) L,
      ‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock (rigidityIndex (j+1) E) (rigidityIndex i.1 y))‖)/D:=
      div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (le_refl _) HB)) hD.le
    _=‖U‖/D+∑ j∈Finset.range r,rigidityLowCost r s t m (j+1) L E y z:=by
      rw [add_div,Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl (fun j hj=>by unfold rigidityLowCost; rw [Finset.sum_div])
    _=_:=by
      rw [show Finset.range r=Finset.range ((r-1)+1) by congr 1; omega,Finset.sum_range_succ']
      simp only [Nat.zero_add]
      have Hsum:(∑ j∈Finset.range (r-1),rigidityLowCost r s t m (j+1+1) L E y z)=
          ∑ j∈Finset.range (r-1),rigidityLowCost r s t m (j+2) L E y z:=by rfl
      rw [Hsum]
      ring

theorem rigidity_separated_upper_with_one (r s t m L:ℕ) (hn:n=r+s+t) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (hm:r+s<m) (E y z:PlaneFock n) (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hy1:‖y‖=1) (hz1:‖z‖=1) (hoff:∀ I:Finset (Fin n),E (pairCoords I)=0)
    (Δ η:ℝ) (hΔ:0≤Δ) (hη:0≤η) (hL:(r:ℝ)/(s:ℝ)*(L:ℝ)≤η)
    (hw:0<min 1 ((r:ℝ)/(s:ℝ)*(L:ℝ)))
    (hξ:Real.sqrt (768*Real.exp 3)*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))≤1/4)
    (H:(1/9:ℝ)*(∑ k∈Finset.range m,min 1 ((r:ℝ)/(s:ℝ)*(k:ℝ))*(‖rigidityIndex k y‖^2+‖rigidityIndex k z‖^2))≤2*Δ):
    let C:=Real.sqrt (768*Real.exp 3)
    let ξ:=C*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))
    ‖Inner.inner ℂ z (wedgeFock E y)‖/Real.sqrt (yang r s t)≤
      (maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*‖E‖*
        (9*Δ/min 1 ((r:ℝ)/(s:ℝ)*(L:ℝ)))+
      rigidityLowCost r s t m 1 L E y z+
      60*ξ*max 1 (2*C)*‖E‖*Real.sqrt Δ:=by
  dsimp only
  have H1:=rigidity_total_cost r s t m L hr hm E y z he hy hz hoff
  have H2:=rigidity_tail_physical r s t m L hn hm ((r:ℝ)/(s:ℝ)) Δ (by positivity) hw E y z he hy hz H
  have H3:=rigidity_higher_physical r s t m (r-1) L hn hrs hst (by omega) hm E y z he hy hz hy1 hz1 Δ η hΔ hη hL hξ H
  dsimp only at H3
  have H4:=div_le_div_of_nonneg_right H2 (Real.sqrt_nonneg (yang r s t))
  have H5:(maxVolume (2*n) (2*r) (2*s) (2*t)*‖E‖*(9*Δ/min 1 ((r:ℝ)/(s:ℝ)*(L:ℝ))))/Real.sqrt (yang r s t)=
      (maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*‖E‖*(9*Δ/min 1 ((r:ℝ)/(s:ℝ)*(L:ℝ))):=by ring
  rw [H5] at H4
  exact H1.trans (add_le_add (add_le_add H4 (le_refl _)) H3)

end YangEvenCuts
