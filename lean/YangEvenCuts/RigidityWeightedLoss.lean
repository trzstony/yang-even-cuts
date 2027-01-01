import YangEvenCuts.RigidityWeightedLossScalar
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityIndex_sum_range (p m:ℕ) (hm:p<m) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    ∑ j∈Finset.range m,rigidityIndex j x=x:=by
  conv_rhs => rw [←rigidityIndex_sum p x hx]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hj'
  exact rigidityIndex_zero p j x hx (by simp only [Finset.mem_range] at hj'; omega)

theorem rigidityIndex_norm_range (p m:ℕ) (hm:p<m) (x:PlaneFock n) (hx:sectorGradeSupport p x):
    ∑ j∈Finset.range m,‖rigidityIndex j x‖^2=‖x‖^2:=by
  rw [←rigidityIndex_norm_partition p x hx]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hj'
  rw [rigidityIndex_zero p j x hx (by simp only [Finset.mem_range] at hj'; omega),norm_zero]
  norm_num

theorem rigidityIndex_paired_inner (r s m:ℕ) (hm:r+s<m) (X y z:PlaneFock n)
    (hX:sectorPairedSupport r X) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z):
    Inner.inner ℂ z (wedgeFock X y)=
      ∑ k∈Finset.range m,Inner.inner ℂ (rigidityIndex k z) (wedgeFock X (rigidityIndex k y)):=by
  conv_lhs => rw [←rigidityIndex_sum_range s m (by omega) y hy,←rigidityIndex_sum_range (r+s) m hm z hz]
  change Inner.inner ℂ _ ((wedgeFockRight X) _) = _
  rw [map_sum,sum_inner]
  simp only [inner_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single k]
  · rfl
  · intro j hj hne
    exact rigidityIndex_orthogonal k j _ _ (Ne.symm hne) (rigidityIndex_singles k z)
      (rigidityIndex_mul r j X _ hX (rigidityIndex_singles j y))
  · exact fun h=>False.elim (h hk)

theorem rigidity_weighted_loss_physical (r s t m:ℕ) (hn:n=r+s+t) (hr:0<r) (hrs:r≤s) (hst:s≤t) (hm:r+s<m)
    (X y z:PlaneFock n) (hX:sectorPairedSupport r X) (hy:sectorGradeSupport s y)
    (hz:sectorGradeSupport (r+s) z) (hX1:‖X‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1):
    let lam:ℝ:=(r:ℝ)/(s:ℝ)
    let Δ:=1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)
    (1/9:ℝ)*(∑ k∈Finset.range m,min 1 (lam*(k:ℝ))*(‖rigidityIndex k y‖^2+‖rigidityIndex k z‖^2))≤2*Δ:=by
  dsimp only
  have hd:=Real.sqrt_pos.2 (yang_pos r s t)
  apply rigidity_weighted_loss_sum m _ (by positivity) _ _ (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
  · rw [rigidityIndex_norm_range s m (by omega) y hy,hy1]; norm_num
  · rw [rigidityIndex_norm_range (r+s) m hm z hz,hz1]; norm_num
  · rw [sub_sub_cancel,rigidityIndex_paired_inner r s m hm X y z hX hy hz,Complex.re_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    have H:=rigidity_index_exp_bound n r s t k hn hr hrs hst X (rigidityIndex k y) hX
      (rigidityIndex_grade s k y hy) (rigidityIndex_singles k y)
    rw [hX1,mul_one] at H
    have H1:=Complex.re_le_norm (Inner.inner ℂ (rigidityIndex k z) (wedgeFock X (rigidityIndex k y)))
    have H2:=norm_inner_le_norm (𝕜:=ℂ) (rigidityIndex k z) (wedgeFock X (rigidityIndex k y))
    apply (div_le_iff₀ hd).mpr
    refine H1.trans (H2.trans ((mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq ?_))
    rw [show -(r:ℝ)/(8*(s:ℝ))*(k:ℝ)= -((r:ℝ)/(s:ℝ))*(k:ℝ)/8 by ring]
    ring

end YangEvenCuts
