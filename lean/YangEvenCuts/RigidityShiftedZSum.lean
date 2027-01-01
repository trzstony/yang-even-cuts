import YangEvenCuts.RigidityShiftedZ
import YangEvenCuts.RigidityOneZero
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_single_zero_l_bound (r s t q:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s)
    (hq:q≤s) (hqt:q≤t) (hhalf:s≤2*(s-q)) (hord:q+r≤s-q) (hst:s≤t)
    (Q E y z z':PlaneFock n) (hQ:sectorPairedSupport q Q) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hz':sectorGradeSupport (q+r+s) z') (hz1:‖z'‖=1)
    (A c h err:ℝ) (hA:0≤A) (hc:0≤c) (hh:0≤h) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ))
    (hdef:‖wedgeFock Q E‖≤c*Real.sqrt (yang q r (s-q+t))*h)
    (hE:‖E‖≤h) (herr:‖z-star (rigidityExtMap Q (Real.sqrt (yang q (r+s) (t-q)))) z'‖≤err)
    (Δ:ℝ) (hΔ:0≤Δ) (H:(r:ℝ)/(s:ℝ)*‖rigidityIndex 1 y‖^2≤18*Δ):
    ‖Inner.inner ℂ (rigidityIndex 0 z) (wedgeFock E (rigidityIndex 1 y))‖/Real.sqrt (yang r s t)≤
      (Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*c+Real.sqrt (1536*Real.exp 3)*err)*h*Real.sqrt (18*Δ):=by
  let T:=rigidityExtMap Q (Real.sqrt (yang q (r+s) (t-q)))
  let e:=z-star T z'
  have hee:sectorGradeSupport (r+s) e:=by
    apply rigidityGrade_sub _ _ _ hz
    exact rigidityExtMap_adjoint_grade q (r+s) Q z' _ hQ (by rwa [show r+s+q=q+r+s by omega])
  have Hnorm:rigidityIndex 0 z=rigidityIndex 0 e+star T (rigidityIndex 0 z'):=by
    unfold e T
    rw [rigidityIndex_sub,rigidityExtMap_adjoint_index q 0 Q z' _ hQ]
    abel
  have HS:=rigidity_shifted_z_term r s t q hn hr hs hq hqt hhalf hord hst Q E (rigidityIndex 1 y) (rigidityIndex 0 z')
    hQ he he1 (rigidityIndex_grade s 1 y hy) (rigidityIndex_singles 1 y) (rigidityIndex_grade (q+r+s) 0 z' hz')
    (rigidityIndex_singles 0 z') A c h hA hc hh hrq hdef Δ hΔ H (hz1 ▸ rigidityIndex_norm_le (q+r+s) 0 z' hz')
  have HE:=rigidity_single_z_error r s t hn (by omega) hst hs E (rigidityIndex 1 y) (rigidityIndex 0 e) he he1
    (rigidityIndex_grade s 1 y hy) (rigidityIndex_singles 1 y) (rigidityIndex_grade (r+s) 0 e hee) (rigidityIndex_singles 0 e) Δ hΔ H
  have HEe:‖rigidityIndex 0 e‖≤err:=(rigidityIndex_norm_le (r+s) 0 e hee).trans herr
  have HE':=mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hE (show 0≤Real.sqrt (1536*Real.exp 3) by positivity)) HEe (norm_nonneg _) (by positivity))
    (Real.sqrt_nonneg (18*Δ))
  rw [Hnorm,inner_add_left]
  have hd:=Real.sqrt_pos.2 (yang_pos r s t)
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) hd.le).trans ?_
  rw [add_div]
  exact (add_le_add (HE.trans HE') HS).trans_eq (by ring)

theorem rigidity_single_zero_l_sum (r s t m L:ℕ) (E y z:PlaneFock n) (B:ℝ) (hB:0≤B)
    (H:‖Inner.inner ℂ (rigidityIndex 0 z) (wedgeFock E (rigidityIndex 1 y))‖/Real.sqrt (yang r s t)≤B):
    ∑ i∈(rigidityLowBand m 1 L).filter (fun i=>¬0< i.2),
      ‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock E (rigidityIndex i.1 y))‖/Real.sqrt (yang r s t)≤B:=by
  classical
  let S:=(rigidityLowBand m 1 L).filter (fun i=>¬0< i.2)
  have HS:∀ i∈S,i=(1,0):=by
    intro i hi
    have hi':=Finset.mem_filter.mp hi
    have h0:i.2=0:=by omega
    exact Prod.ext (rigidity_single_zero_l m L i hi'.1 h0) h0
  by_cases h:(1,0)∈S
  · change (∑ i∈S,_)≤_
    rw [Finset.sum_eq_single (1,0)]
    · exact H
    · intro i hi hne; exact False.elim (hne (HS i hi))
    · exact fun hnot=>False.elim (hnot h)
  · have Hempty:S=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>h (HS i hi ▸ hi))
    change (∑ i∈S,_)≤_
    rw [Hempty,Finset.sum_empty]
    exact hB

end YangEvenCuts
