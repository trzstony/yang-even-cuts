import YangEvenCuts.RigidityReference
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_decrement_one (c a b d:ℕ) (hd:0<d) (ha:d≤a) (hb:d≤b):
    yang c (a-d) (b-d)≤yang c (a-1) (b-1):=by
  have H:=sector_yang_decrement_many c (a-d) (b-d) (d-1)
  simpa only [show a-d+(d-1)=a-1 by omega,show b-d+(d-1)=b-1 by omega] using H

theorem rigidity_decrement_two (c a b d:ℕ) (hc:0<c) (hca:a≤c) (hab:a≤b) (hd:2≤d) (ha:d≤a) (hb:d≤b):
    yang c (a-d) (b-d)≤(3/4:ℝ)*yang c (a-1) (b-1):=by
  have H:=sector_yang_decrement_many c (a-d) (b-d) (d-2)
  rw [show a-d+(d-2)=a-2 by omega,show b-d+(d-2)=b-2 by omega] at H
  have HH:=sector_yang_decrement_bound c (a-2) (b-2) (by omega)
  rw [show a-2+1=a-1 by omega,show b-2+1=b-1 by omega] at HH
  have Hc:(a-2:ℕ)≤c:=by omega
  have hcR:0<(c:ℝ):=by exact_mod_cast hc
  have HC:((a-2:ℕ):ℝ)+1≤c:=by exact_mod_cast (show a-2+1≤c by omega)
  have Hratio:(1/4:ℝ)≤(c:ℝ)/(2*((c:ℝ)+(a-2:ℕ)+1)):=by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have Hval:yang c (a-2) (b-2)/yang c (a-1) (b-1)≤3/4:=HH.trans (by linarith)
  exact H.trans ((div_le_iff₀ (yang_pos _ _ _)).mp Hval)

theorem rigidity_wedge_index_vanish (c a b d:ℕ) (hn:n=c+a+b) (hb:b<d)
    (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport a x) (hs:sectorSinglesDegree d x):
    wedgeFock R x=0:=by
  have H:‖wedgeFock R x‖^2=0:=by
    rw [sectorNorm_partition (wedgeFock R x)]
    simp_rw [subsetWedge_sector _ _ _ (fun U h=>by obtain ⟨I,_,he⟩:=hR U h; exact ⟨I,he⟩)]
    apply Finset.sum_eq_zero
    intro M hM
    by_cases hz:subsetSector M x=0
    · rw [hz,wedgeFock_zero_right,norm_zero,zero_pow (by decide)]
    have H:∃ U,subsetSector M x U≠0:=by
      by_contra! H
      apply hz
      ext U
      exact H U
    obtain ⟨U,hU⟩:=H
    obtain ⟨hMU,hxU⟩:=sectorNorm_mask_support M x U hU
    have hc:M.card=2*d:=by rw [←hMU,hs _ hxU]
    rw [rigidityMask_zero_over c a b d hn hb R x hR hx M hc,norm_zero,zero_pow (by decide)]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (wedgeFock R x)])

theorem rigidityQuadratic_index (c a b d:ℕ) (hn:n=c+a+b) (hd0:0<d)
    (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport a x) (hs:sectorSinglesDegree d x)
    (L:ℝ) (hL0:0≤L)
    (hL:∀ i h:Fin n,i≠h→sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>R (pairCoords I))≤L):
    ‖wedgeFock R x‖^2≤yang c (a-1) (b-1)*L*‖x‖^2:=by
  by_cases ha:d≤a
  · by_cases hb:d≤b
    · have H:=rigidityIndex_wedge_bound c a b d hn ha hb hd0 R x hR hx hs L hL0 hL
      exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rigidity_decrement_one c a b d hd0 ha hb) hL0) (sq_nonneg _))
    · rw [rigidity_wedge_index_vanish c a b d hn (by omega) R x hR hx hs,norm_zero,zero_pow (by decide)]
      positivity [yang_pos c (a-1) (b-1)]
  · have hzero:x=0:=by
      rw [←rigidityIndex_fixed d x hs]
      exact rigidityIndex_zero a d x hx (by omega)
    rw [hzero,wedgeFock_zero_right,norm_zero]
    norm_num

theorem rigidityQuadratic_index_improved (c a b d:ℕ) (hn:n=c+a+b) (hc:0<c) (hca:a≤c) (hab:a≤b) (hd:2≤d)
    (R x:PlaneFock n) (hR:sectorPairedSupport c R) (hx:sectorGradeSupport a x) (hs:sectorSinglesDegree d x)
    (L:ℝ) (hL0:0≤L)
    (hL:∀ i h:Fin n,i≠h→sectorNormSq ((Finset.univ.erase i).erase h) c (fun I=>R (pairCoords I))≤L):
    ‖wedgeFock R x‖^2≤(3/4:ℝ)*yang c (a-1) (b-1)*L*‖x‖^2:=by
  by_cases ha:d≤a
  · by_cases hb:d≤b
    · have H:=rigidityIndex_wedge_bound c a b d hn ha hb (by omega) R x hR hx hs L hL0 hL
      exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rigidity_decrement_two c a b d hc hca hab hd ha hb) hL0) (sq_nonneg _))
    · rw [rigidity_wedge_index_vanish c a b d hn (by omega) R x hR hx hs,norm_zero,zero_pow (by decide)]
      positivity [yang_pos c (a-1) (b-1)]
  · have hzero:x=0:=by rw [←rigidityIndex_fixed d x hs]; exact rigidityIndex_zero a d x hx (by omega)
    rw [hzero,wedgeFock_zero_right,norm_zero]
    norm_num

theorem rigidityQuadratic_flat_cost (c a b:ℕ):
    yang c a b/yang c (a+1) (b+1)*
      (((a:ℝ)+b+2)*((a:ℝ)+b+1)/(((c:ℝ)+a+b+2)*((c:ℝ)+a+b+1)))=
      (((a:ℝ)+1)*((b:ℝ)+1))/(((c:ℝ)+a+1)*((c:ℝ)+b+1)):=stringDeflate_avoid_ratio c a b

end YangEvenCuts
