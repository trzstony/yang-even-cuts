import YangEvenCuts.RigiditySeparatedPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_loss_zero_paired (p m:ℕ) (hm:p<m) (lam:ℝ) (hlam:0<lam)
    (x:PlaneFock n) (hx:sectorGradeSupport p x)
    (H:∑ k∈Finset.range m,min 1 (lam*(k:ℝ))*‖rigidityIndex k x‖^2≤0):
    sectorPairedSupport p x:=by
  have He:x=rigidityPaired x:=by
    ext S
    rw [rigidityPaired,rigidityIndex_apply]
    by_cases h:x S=0
    · simp [h]
    obtain ⟨j,hj,hj'⟩:=rigidityIndex_exists p x hx S h
    have hz:j=0:=by
      by_contra Hn
      have hj0:0<j:=Nat.pos_of_ne_zero Hn
      have H1:=Finset.single_le_sum (s:=Finset.range m) (f:=fun k:ℕ=>min 1 (lam*(k:ℝ))*‖rigidityIndex k x‖^2)
        (fun k hk=>by positivity) (Finset.mem_range.mpr (by omega):j∈Finset.range m)
      have H2:0<min 1 (lam*(j:ℝ)):=lt_min (by norm_num) (by positivity)
      have H3:rigidityIndex j x≠0:=by
        intro H
        have HE:=congrArg (fun y:PlaneFock n=>y S) H
        rw [rigidityIndex_apply,if_pos hj'] at HE
        exact h HE
      have H4:0<‖rigidityIndex j x‖^2:=by positivity
      exact (not_lt_of_ge (H1.trans H)) (mul_pos H2 H4)
    rw [if_pos (by omega)]
  rw [He]
  exact rigidityPaired_support p x hx

theorem rigidity_zero_loss_contradiction (r s t m:ℕ) (hn:n=r+s+t) (hr:0<r) (hrs:r≤s) (hst:s≤t) (hm:r+s<m)
    (X E y z:PlaneFock n) (hX:sectorPairedSupport r X) (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y)
    (hz:sectorGradeSupport (r+s) z) (hX1:‖X‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (hoff:∀ I:Finset (Fin n),E (pairCoords I)=0) (hE:‖E‖>0)
    (a:ℝ) (ha:0≤a) (ha1:a≤1) (hsq:a^2+‖E‖^2=1)
    (H:Real.sqrt (yang r s t)≤(Inner.inner ℂ z (wedgeFock ((a:ℂ) • X+E) y)).re):
    0<1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t):=by
  have HN:=rigidity_separated_need_physical r s t hn X E y z hX he hy hz hX1 hy1 hz1 a ha ha1 hsq H
  dsimp only at HN
  by_contra! H0
  have hΔ:1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)=0:=le_antisymm H0 HN.1
  have HL:=rigidity_weighted_loss_physical r s t m hn hr hrs hst hm X y z hX hy hz hX1 hy1 hz1
  dsimp only at HL
  rw [hΔ,mul_zero] at HL
  let lam:ℝ:=(r:ℝ)/(s:ℝ)
  have hs:0<s:=by omega
  have hlam:0<lam:=by unfold lam; positivity
  have Hsum:(∑ k∈Finset.range m,min 1 (lam*(k:ℝ))*‖rigidityIndex k y‖^2)+(∑ k∈Finset.range m,min 1 (lam*(k:ℝ))*‖rigidityIndex k z‖^2)≤0:=by
    simp only [mul_add,Finset.sum_add_distrib] at HL
    unfold lam
    linarith only [HL]
  have Hy:0≤∑ k∈Finset.range m,min 1 (lam*(k:ℝ))*‖rigidityIndex k y‖^2:=by unfold lam; positivity
  have Hz:0≤∑ k∈Finset.range m,min 1 (lam*(k:ℝ))*‖rigidityIndex k z‖^2:=by unfold lam; positivity
  have Hyp:=rigidity_loss_zero_paired s m (by omega) lam hlam y hy (by linarith only [Hsum,Hz])
  have Hzp:=rigidity_loss_zero_paired (r+s) m hm lam hlam z hz (by linarith only [Hsum,Hy])
  have Hzero:Inner.inner ℂ z (wedgeFock E y)=0:=by
    rw [rigidityInner_volume (r+s) E y z hz,sector_fullVolume_swap12 _ _ _ (sectorGradeSupport_even r E he),
      sector_fullVolume_swap23 _ _ _ (sectorGradeSupport_even r E he)]
    exact rigidityVolume_one_off s t y (rigidityDual z) E Hyp (rigidityDual_paired z t (r+s) (by omega) Hzp) hoff
  rw [hΔ,Hzero,norm_zero,zero_div,mul_zero,add_zero] at HN
  nlinarith only [HN.2,sq_pos_of_pos hE]

end YangEvenCuts
