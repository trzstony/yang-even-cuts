import YangEvenCuts.RigidityShiftedZSum
import YangEvenCuts.RigidityShiftedYSum
import YangEvenCuts.RigiditySeparatedAssembly
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_single_assembly (r s t q m L:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s)
    (hq:q≤s) (hqt:q≤t) (hhalf:s≤2*(s-q)) (hord:q+r≤s-q) (hst:s≤t) (hm:r+s< m)
    (hsat:(r:ℝ)/(s:ℝ)*((L:ℝ)+1)≤1)
    (Q E y y' z z':PlaneFock n) (hQ:sectorPairedSupport q Q) (he:sectorGradeSupport r E)
    (hy:sectorGradeSupport s y) (hy':sectorGradeSupport (s-q) y') (hz:sectorGradeSupport (r+s) z) (hz':sectorGradeSupport (q+r+s) z')
    (hy1:‖y'‖=1) (hz1:‖z'‖=1)
    (A c errY errZ:ℝ) (hA:0≤A) (hc:0≤c) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ))
    (hdef:‖wedgeFock Q (rigidityIndex 1 E)‖≤c*Real.sqrt (yang q r (s-q+t))*‖E‖)
    (herrY:‖y-rigidityExtMap Q (Real.sqrt (yang q (s-q) (r+t))) y'‖≤errY)
    (herrZ:‖z-star (rigidityExtMap Q (Real.sqrt (yang q (r+s) (t-q)))) z'‖≤errZ)
    (Δ:ℝ) (hΔ:0≤Δ)
    (H:(1/9:ℝ)*(∑ k∈Finset.range m,min 1 ((r:ℝ)/(s:ℝ)*(k:ℝ))*(‖rigidityIndex k y‖^2+‖rigidityIndex k z‖^2))≤2*Δ):
    rigidityLowCost r s t m 1 L E y z≤
      (3*Real.sqrt (768*Real.exp 3)*Real.sqrt (6*A)*c+Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*c+
        3*Real.sqrt (2304*Real.exp 3)*errY+Real.sqrt (1536*Real.exp 3)*errZ)*‖E‖*Real.sqrt (18*Δ):=by
  let lam:ℝ:=(r:ℝ)/(s:ℝ)
  let w:=fun k:ℕ=>min 1 (lam*(k:ℝ))
  let S:=rigidityLowBand m 1 L
  have hY:0≤∑ k∈Finset.range m,w k*‖rigidityIndex k y‖^2:=by unfold w lam; positivity
  have hZ:0≤∑ k∈Finset.range m,w k*‖rigidityIndex k z‖^2:=by unfold w lam; positivity
  simp only [mul_add,Finset.sum_add_distrib] at H
  change (1/9:ℝ)*(∑ k∈Finset.range m,w k*‖rigidityIndex k y‖^2)+(1/9:ℝ)*(∑ k∈Finset.range m,w k*‖rigidityIndex k z‖^2)≤2*Δ at H
  have HY:(∑ k∈Finset.range m,w k*‖rigidityIndex k y‖^2)≤18*Δ:=by linarith only [H,hZ]
  have HZ:(∑ k∈Finset.range m,w k*‖rigidityIndex k z‖^2)≤18*Δ:=by linarith only [H,hY]
  have HY1:=Finset.single_le_sum (s:=Finset.range m) (f:=fun k=>w k*‖rigidityIndex k y‖^2)
    (fun k hk=>by unfold w lam; positivity) (Finset.mem_range.mpr (by omega):1∈Finset.range m)
  have hlam:lam≤1:=by
    have H1:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤(L:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) L]) (show 0≤lam by unfold lam; positivity)
    linarith only [H1,hsat]
  have HY2:lam*‖rigidityIndex 1 y‖^2≤18*Δ:=by
    have H1:=HY1.trans HY
    simpa only [w,Nat.cast_one,mul_one,min_eq_right hlam] using H1
  have HE:=rigidityIndex_norm_le r 1 E he
  have HEg:=rigidityIndex_grade r 1 E he
  have HEs:=rigidityIndex_singles 1 E
  have Hpos:=rigidity_single_positive_l r s t q m L hn hr hs hq hhalf hord hst hm hsat Q (rigidityIndex 1 E) y y' z hQ HEg HEs hy hy' hz hy1 A c ‖E‖ errY hA hc (norm_nonneg _) hrq hdef HE herrY Δ hΔ HZ
  have Hzero:=rigidity_single_zero_l_bound r s t q hn hr hs hq hqt hhalf hord hst Q (rigidityIndex 1 E) y z z'
    hQ HEg HEs hy hz hz' hz1 A c ‖E‖ errZ hA hc (norm_nonneg _) hrq hdef HE herrZ Δ hΔ HY2
  have hErrZ:0≤errZ:=(norm_nonneg _).trans herrZ
  have HzeroS:=rigidity_single_zero_l_sum r s t m L (rigidityIndex 1 E) y z _ (by positivity) Hzero
  unfold rigidityLowCost
  rw [←Finset.sum_filter_add_sum_filter_not S (fun i=>0< i.2)]
  exact (add_le_add Hpos HzeroS).trans_eq (by ring)

end YangEvenCuts
