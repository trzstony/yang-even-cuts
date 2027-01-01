import YangEvenCuts.RigidityQuadraticCost
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

theorem rigidity_decrement_exp (r s t k:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) (hk:k≤s):
    yang r (s-k) (t-k)≤Real.exp (-(r:ℝ)/(4*(s:ℝ))*(k:ℝ))*yang r s t:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have H:=sector_yang_decrement_bound r (s-(k+1)) (t-(k+1)) (by omega)
    rw [show s-(k+1)+1=s-k by omega,show t-(k+1)+1=t-k by omega] at H
    have hr0:0<(r:ℝ):=by exact_mod_cast hr
    have hs0:0<(s:ℝ):=by exact_mod_cast (show 0<s by omega)
    have hR:((r:ℝ)+(s-(k+1):ℕ)+1)≤2*(s:ℝ):=by
      exact_mod_cast (show r+(s-(k+1))+1≤2*s by omega)
    have HH:(r:ℝ)/(4*(s:ℝ))≤(r:ℝ)/(2*((r:ℝ)+(s-(k+1):ℕ)+1)):=div_le_div_of_nonneg_left hr0.le (by positivity) (by linarith)
    have H1:yang r (s-(k+1)) (t-(k+1))/yang r (s-k) (t-k)≤Real.exp (-(r:ℝ)/(4*(s:ℝ))):=by
      apply H.trans
      have H2:=Real.add_one_le_exp (-(r:ℝ)/(4*(s:ℝ)))
      rw [neg_div] at H2 ⊢
      linarith only [HH,H2]
    have H2:yang r (s-(k+1)) (t-(k+1))≤Real.exp (-(r:ℝ)/(4*(s:ℝ)))*yang r (s-k) (t-k):=(div_le_iff₀ (yang_pos _ _ _)).mp H1
    refine H2.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_nonneg _)).trans_eq ?_)
    rw [←mul_assoc,←Real.exp_add]
    push_cast
    congr 2
    ring

theorem rigidity_index_exp_bound (n r s t k:ℕ) (hn:n=r+s+t) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (R x:PlaneFock n) (hR:sectorPairedSupport r R) (hx:sectorGradeSupport s x) (hs:sectorSinglesDegree k x):
    ‖wedgeFock R x‖≤Real.sqrt (yang r s t)*Real.exp (-(r:ℝ)/(8*(s:ℝ))*(k:ℝ))*‖R‖*‖x‖:=by
  by_cases hk:k≤s
  · have H:‖wedgeFock R x‖^2≤yang r (s-k) (t-k)*‖R‖^2*‖x‖^2:=by
      rw [sectorNorm_partition (wedgeFock R x),sectorNorm_partition x,Finset.mul_sum]
      simp_rw [subsetWedge_sector _ _ _ (fun U h=>by obtain ⟨I,_,he⟩:=hR U h; exact ⟨I,he⟩)]
      apply Finset.sum_le_sum
      intro M hm
      by_cases hz:subsetSector M x=0
      · rw [hz,wedgeFock_zero_right,norm_zero]
        norm_num
      have H:∃ U,subsetSector M x U≠0:=by
        by_contra! H
        apply hz
        ext U
        exact H U
      obtain ⟨U,hU⟩:=H
      obtain ⟨hMU,hxU⟩:=sectorNorm_mask_support M x U hU
      have hvalid:∀ j∈M,subsetMate j∉M:=by rw [←hMU]; exact sectorSingle_valid _
      have hc:M.card=2*k:=by rw [←hMU,hs _ hxU]
      have H:=rigidityMask_exact_bound r s t k hn hk (by omega) R x hR hx M hvalid hc
      exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sectorPaired_restriction_norm M r R) (yang_pos _ _ _).le) (sq_nonneg _))
    have H' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rigidity_decrement_exp r s t k hr hrs hst hk) (sq_nonneg ‖R‖)) (sq_nonneg ‖x‖)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (yang_pos _ _ _).le,←Real.exp_nat_mul]
    refine (H.trans H').trans_eq ?_
    push_cast
    have Hexp:(2:ℝ)*(-(r:ℝ)/(8*(s:ℝ))*(k:ℝ))=-(r:ℝ)/(4*(s:ℝ))*(k:ℝ):=by ring
    rw [Hexp]
    ring
  · have hz:x=0:=by rw [←rigidityIndex_fixed k x hs]; exact rigidityIndex_zero s k x hx (by omega)
    rw [hz,wedgeFock_zero_right,norm_zero]
    positivity

end YangEvenCuts
