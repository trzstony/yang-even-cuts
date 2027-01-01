import YangEvenCuts.SectorColorGroupedBound
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000
variable {n:ℕ}

/-- The exact colored-sector estimate, with an explicit absolute constant. -/
theorem sectorThree_sharp_order (r s t j k l:ℕ) (hn:n=r+s+t)
    (hrs:r≤s) (hst:s≤t) (hs:0<s) (hj:0<j)
    (u v w:PlaneFock n) (hu:sectorGradeSupport r u) (hv:sectorGradeSupport s v)
    (h1:sectorSinglesDegree j u) (h2:sectorSinglesDegree k v) (h3:sectorSinglesDegree l w):
    ‖fullVolume u v w‖^2≤
      (768*Real.exp 3*(r:ℝ)*((k:ℝ)+j)/((s:ℝ)*(j:ℝ)))^j*yang r s t*(‖u‖^2*‖v‖^2*‖w‖^2):=by
  classical
  by_cases hzero:fullVolume u v w=0
  · rw [hzero,norm_zero,zero_pow (by norm_num)]
    positivity [(yang_pos r s t)]
  obtain ⟨X,Y,Z,hXY,hXZ,hYZ,hcover,hX,hY,hZ⟩:=sector_fullVolume_partition_nonzero u v w hzero
  have hXC:=sectorFull_card X
  rw [hu _ hX,h1 _ hX] at hXC
  have hjr:j≤r:=by omega
  have hcounts:=sectorThree_counts X Y Z hXY hXZ hYZ hcover j k l (h1 _ hX) (h2 _ hY) (h3 _ hZ)
  have hkl:l≤j+k:=hcounts.2.2.2.2.2
  have Hcount:=sectorColor_retained_count X Y Z hXY hXZ hYZ hcover s j k l (hv _ hY) (h1 _ hX) (h2 _ hY) (h3 _ hZ)
  have HC:=sectorColor_retained_exact X Y Z hXY hXZ hYZ hcover s j k l (hv _ hY) (h1 _ hX) (h2 _ hY) (h3 _ hZ)
  rw [HC] at Hcount
  change 2^n≤2^(2*j+1)*sectorRetentionNumber n j k l at Hcount
  have hR:0<(sectorRetentionNumber n j k l:ℝ):=by
    have hR:0<sectorRetentionNumber n j k l:=by
      by_contra! H
      rw [Nat.eq_zero_of_le_zero H,mul_zero] at Hcount
      exact (not_le_of_gt (pow_pos (by decide:0<2) _)) Hcount
    exact_mod_cast hR
  let A:= (2*Real.exp 3*((k:ℝ)+j)/(j:ℝ))^j
  let B:= (6*(r:ℝ)/(s:ℝ))^j*yang r s t
  let C:=Real.sqrt A*Real.sqrt B*‖u‖*‖v‖*‖w‖
  have hA:0≤A:=by unfold A; positivity
  have hB:0≤B:=by unfold B; positivity [(yang_pos r s t)]
  have hC:0≤C:=by unfold C; positivity
  have H (D:Finset (Fin n)):‖sectorRetainedVolume D s j u v w‖≤C:=by
    rw [sectorColor_grouped_equality]
    exact sectorGroupedVolume_bound r s t j k l hn hrs hst hs hj hjr hkl u v w hu h1 h2 h3 D
  have Hnorm:=norm_sum_le (Finset.univ:Finset (Finset (Fin n))) (fun D=>sectorRetainedVolume D s j u v w)
  have Hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun D _=>H D)
  have HB:=Hnorm.trans Hsum
  rw [sectorColor_full_average s j k l u v w hv h1 h2 h3,norm_mul,Complex.norm_natCast,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_finset,Fintype.card_fin] at HB
  have hcountR: (2:ℝ)^n≤2^(2*j+1)*(sectorRetentionNumber n j k l:ℝ):=by exact_mod_cast Hcount
  have HE:‖fullVolume u v w‖≤2^(2*j+1)*C:=by
    apply le_of_mul_le_mul_left _ hR
    push_cast at HB
    calc
      _≤(2:ℝ)^n*C:=HB
      _≤2^(2*j+1)*(sectorRetentionNumber n j k l:ℝ)*C:=mul_le_mul_of_nonneg_right hcountR hC
      _=_:=by ring
  have HP:(2:ℝ)^(2*j+1)≤8^j:=by
    have h:2*j+1≤3*j:=by omega
    calc
      _≤(2:ℝ)^(3*j):=pow_le_pow_right₀ (by norm_num) h
      _=_:=by rw [pow_mul]; norm_num
  have HH:‖fullVolume u v w‖≤8^j*C:=HE.trans (mul_le_mul_of_nonneg_right HP hC)
  have HH2:=pow_le_pow_left₀ (norm_nonneg _) HH 2
  rw [mul_pow,show ((8:ℝ)^j)^2=64^j by rw [←pow_mul,mul_comm,pow_mul]; norm_num] at HH2
  unfold C at HH2
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB] at HH2
  unfold A B at HH2
  refine HH2.trans_eq ?_
  let x:ℝ:=2*Real.exp 3*((k:ℝ)+j)/(j:ℝ)
  let y:ℝ:=6*(r:ℝ)/(s:ℝ)
  have he:64*x*y=768*Real.exp 3*(r:ℝ)*((k:ℝ)+j)/((s:ℝ)*(j:ℝ)):=by
    unfold x y
    field_simp
    <;> ring
  change 64^j*(x^j*(y^j*yang r s t)*‖u‖^2*‖v‖^2*‖w‖^2)=_
  rw [←he,mul_pow,mul_pow]
  ring

end YangEvenCuts
