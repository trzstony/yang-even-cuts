import YangEvenCuts.RigidityHigherSum
import YangEvenCuts.RigiditySeparatedPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

def rigidityLowBand (m j L:ℕ):Finset (ℕ×ℕ):=
  ((Finset.range m)×ˢ(Finset.range m)).filter (fun i=>i.1≤ i.2+j∧i.2≤ i.1+j∧j≤ i.1+i.2∧min i.1 i.2≤L)

theorem rigidityLowBand_mem (m j L:ℕ) (i:ℕ×ℕ) (hi:i∈rigidityLowBand m j L):
    i.1< m∧i.2< m∧i.1≤ i.2+j∧i.2≤ i.1+j∧j≤ i.1+i.2∧min i.1 i.2≤L:=by
  simpa [rigidityLowBand,Finset.mem_product,Finset.mem_range,and_assoc] using hi

theorem rigidityIndex_norm_le (p j:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport p x):‖rigidityIndex j x‖≤‖x‖:=by
  by_cases hj:p<j
  · rw [rigidityIndex_zero p j x hx hj,norm_zero]; positivity
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [←rigidityIndex_norm_partition p x hx]
    exact Finset.single_le_sum (f:=fun i=>‖rigidityIndex i x‖^2) (fun i hi=>sq_nonneg _) (Finset.mem_range.mpr (by omega))

theorem rigidity_higher_one_physical (r s t m j L:ℕ) (hn:n=r+s+t) (hrs:r≤s) (hst:s≤t) (hs:0<s) (hj:0<j)
    (hm:r+s< m) (E y z:PlaneFock n) (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hy1:‖y‖=1) (hz1:‖z‖=1) (Δ η:ℝ) (hΔ:0≤Δ) (hη:0≤η)
    (hL:(r:ℝ)/(s:ℝ)*(L:ℝ)≤η)
    (hξ:Real.sqrt (768*Real.exp 3)*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))≤1)
    (H:(1/9:ℝ)*(∑ k∈Finset.range m,min 1 ((r:ℝ)/(s:ℝ)*(k:ℝ))*(‖rigidityIndex k y‖^2+‖rigidityIndex k z‖^2))≤2*Δ):
    let C:=Real.sqrt (768*Real.exp 3)
    let ξ:=C*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))
    ∑ i∈rigidityLowBand m j L,‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock (rigidityIndex j E) (rigidityIndex i.1 y))‖/Real.sqrt (yang r s t)≤
      ξ^(j-1)*max 1 (2*C)*‖rigidityIndex j E‖*(2*(j:ℝ)+1)*6*Real.sqrt Δ:=by
  dsimp only
  let C:=Real.sqrt (768*Real.exp 3)
  let lam:ℝ:=(r:ℝ)/(s:ℝ)
  let ξ:=C*Real.sqrt (η+2*lam)
  let w:=fun k:ℕ=>min 1 (lam*(k:ℝ))
  let S:=rigidityLowBand m j L
  let yk:=fun k:ℕ=>‖rigidityIndex k y‖
  let zk:=fun k:ℕ=>‖rigidityIndex k z‖
  let b:=ξ^(j-1)*max 1 (2*C)*‖rigidityIndex j E‖
  have hb:0≤b:=by unfold b ξ C lam; positivity
  have hY:∑ k∈Finset.range m,yk k^2=1:=by unfold yk; rw [rigidityIndex_norm_range s m (by omega) y hy,hy1]; norm_num
  have hZ:∑ k∈Finset.range m,zk k^2=1:=by unfold zk; rw [rigidityIndex_norm_range (r+s) m hm z hz,hz1]; norm_num
  have H':∑ k∈Finset.range m,w k*(yk k^2+zk k^2)≤18*Δ:=by change (∑ k∈Finset.range m,min 1 (lam*(k:ℝ))*(‖rigidityIndex k y‖^2+‖rigidityIndex k z‖^2))≤_; linarith only [H]
  have HF (i:ℕ×ℕ) (hi:i∈S):i.1< m∧i.2< m∧i.1≤ i.2+j∧i.2≤ i.1+j:=
    let HH:=rigidityLowBand_mem m j L i hi; ⟨HH.1,HH.2.1,HH.2.2.1,HH.2.2.2.1⟩
  have Hsum:=rigidity_weighted_band m j S w yk zk (fun _=>by unfold w lam; positivity) (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hY hZ HF Δ hΔ H'
  change (∑ i∈S,_)≤b*(2*(j:ℝ)+1)*6*Real.sqrt Δ
  calc
    _≤∑ i∈S,b*((Real.sqrt (w i.1)+Real.sqrt (w i.2))*yk i.1*zk i.2):=by
      apply Finset.sum_le_sum
      intro i hi
      have HH:=rigidityLowBand_mem m j L i hi
      have HC:=rigidity_shift_cost r s t j i.1 i.2 hn hrs hst hs hj (rigidityIndex j E) (rigidityIndex i.1 y) (rigidityIndex i.2 z)
        (rigidityIndex_grade r j E he) (rigidityIndex_grade s i.1 y hy) (rigidityIndex_grade (r+s) i.2 z hz)
        (rigidityIndex_singles j E) (rigidityIndex_singles i.1 y) (rigidityIndex_singles i.2 z)
      have HC':=rigidity_shift_factor lam C η (by unfold lam; positivity) (by unfold C; positivity) hη j i.1 i.2 L hj HH.2.2.1 HH.2.2.2.1 HH.2.2.2.2.1 HH.2.2.2.2.2 hL hξ
      let v:=C*Real.sqrt (lam*((i.1:ℝ)+j)/(j:ℝ))
      have hv:0≤v:=by unfold v C lam; positivity
      change _≤v^j*‖rigidityIndex j E‖*yk i.1*zk i.2 at HC
      have HP:v^j≤ξ^(j-1)*max 1 (2*C)*(Real.sqrt (w i.1)+Real.sqrt (w i.2)):=by
        rw [show j=j-1+1 by omega,pow_succ]
        rw [show j-1+1-1=j-1 by omega]
        have HP:=pow_le_pow_left₀ hv HC'.1 (j-1)
        exact (mul_le_mul HP HC'.2 hv (by positivity)).trans_eq (by ring)
      refine HC.trans ?_
      have HM:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HP (norm_nonneg (rigidityIndex j E))) (show 0≤yk i.1 from norm_nonneg _)) (show 0≤zk i.2 from norm_nonneg _)
      unfold b
      exact HM.trans_eq (by ring)
    _=b*(∑ i∈S,(Real.sqrt (w i.1)+Real.sqrt (w i.2))*yk i.1*zk i.2):=by rw [Finset.mul_sum]
    _≤_:= (mul_le_mul_of_nonneg_left Hsum hb).trans_eq (by ring)

theorem rigidity_higher_physical (r s t m J L:ℕ) (hn:n=r+s+t) (hrs:r≤s) (hst:s≤t) (hs:0<s)
    (hm:r+s<m) (E y z:PlaneFock n) (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hy1:‖y‖=1) (hz1:‖z‖=1) (Δ η:ℝ) (hΔ:0≤Δ) (hη:0≤η)
    (hL:(r:ℝ)/(s:ℝ)*(L:ℝ)≤η)
    (hξ:Real.sqrt (768*Real.exp 3)*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))≤1/4)
    (H:(1/9:ℝ)*(∑ k∈Finset.range m,min 1 ((r:ℝ)/(s:ℝ)*(k:ℝ))*(‖rigidityIndex k y‖^2+‖rigidityIndex k z‖^2))≤2*Δ):
    let C:=Real.sqrt (768*Real.exp 3)
    let ξ:=C*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))
    ∑ j∈Finset.range J, (∑ i∈rigidityLowBand m (j+2) L,‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock (rigidityIndex (j+2) E) (rigidityIndex i.1 y))‖/Real.sqrt (yang r s t))≤
      60*ξ*max 1 (2*C)*‖E‖*Real.sqrt Δ:=by
  dsimp only
  let C:=Real.sqrt (768*Real.exp 3)
  let ξ:=C*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))
  let f:=fun j:ℕ=>∑ i∈rigidityLowBand m j L,‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock (rigidityIndex j E) (rigidityIndex i.1 y))‖/Real.sqrt (yang r s t)
  change (∑ j∈Finset.range J,f (j+2))≤60*ξ*max 1 (2*C)*‖E‖*Real.sqrt Δ
  apply rigidity_higher_sum J ξ (max 1 (2*C)) ‖E‖ Δ (by positivity) hξ (by positivity) (norm_nonneg _) hΔ (fun j=>‖rigidityIndex j E‖) f (fun _=>norm_nonneg _) (fun j=>rigidityIndex_norm_le r j E he)
  intro j hj
  have H1:=rigidity_higher_one_physical r s t m (j+2) L hn hrs hst hs (by omega) hm E y z he hy hz hy1 hz1 Δ η hΔ hη hL (hξ.trans (by norm_num)) H
  dsimp only at H1
  rw [show j+2-1=j+1 by omega] at H1
  push_cast at H1
  exact H1

end YangEvenCuts
