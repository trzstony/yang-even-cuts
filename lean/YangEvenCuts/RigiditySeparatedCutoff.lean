import YangEvenCuts.RigiditySeparatedContradiction
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

theorem rigidity_cutoff (lam Δ:ℝ) (hlam:0<lam) (hlam1:lam≤1/4) (hΔ:0<Δ)
    (hsmall:Real.sqrt (Real.sqrt Δ)+Real.sqrt lam+lam≤1):
    let η:=Real.sqrt (Real.sqrt Δ)+Real.sqrt lam
    let L:=⌊η/lam⌋₊
    η/2≤lam*(L:ℝ) ∧ lam*(L:ℝ)≤η ∧ lam*((L:ℝ)+1)≤1 ∧
    0<min 1 (lam*(L:ℝ)) ∧ Real.sqrt Δ/min 1 (lam*(L:ℝ))≤2*Real.sqrt (Real.sqrt Δ):=by
  dsimp only
  let η:=Real.sqrt (Real.sqrt Δ)+Real.sqrt lam
  let L:=⌊η/lam⌋₊
  have hη:0<η:=by unfold η; positivity
  have hl:2*lam≤Real.sqrt lam:=by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hlam.le]
    nlinarith [mul_nonneg hlam.le (sub_nonneg.mpr hlam1)]
  have hlη:2*lam≤η:=hl.trans (by unfold η; linarith [Real.sqrt_nonneg (Real.sqrt Δ)])
  have H1:lam*(L:ℝ)≤η:=by
    have H:((L:ℕ):ℝ)≤η/lam:=Nat.floor_le (by positivity)
    have H':(L:ℝ)*lam≤η:=(le_div_iff₀ hlam).mp H
    linarith
  have H2:η<lam*((L:ℝ)+1):=by
    have H:η/lam<(L:ℝ)+1:=Nat.lt_floor_add_one _
    have H':η<((L:ℝ)+1)*lam:=(div_lt_iff₀ hlam).mp H
    linarith
  have H3:η/2≤lam*(L:ℝ):=by linarith
  have H4:lam*((L:ℝ)+1)≤1:=by unfold η at H1; linarith
  have H5:lam*(L:ℝ)≤1:=by linarith
  change η/2≤lam*(L:ℝ) ∧ lam*(L:ℝ)≤η ∧ lam*((L:ℝ)+1)≤1 ∧
    0<min 1 (lam*(L:ℝ)) ∧ Real.sqrt Δ/min 1 (lam*(L:ℝ))≤2*Real.sqrt (Real.sqrt Δ)
  rw [min_eq_right H5]
  refine ⟨H3,H1,H4,by linarith,?_⟩
  apply (div_le_iff₀ (by linarith :0<lam*(L:ℝ))).mpr
  have H6:=mul_le_mul_of_nonneg_left H3 (show 0≤2*Real.sqrt (Real.sqrt Δ) by positivity)
  have H7:Real.sqrt (Real.sqrt Δ)≤η:=by unfold η; linarith [Real.sqrt_nonneg lam]
  have H8:=mul_le_mul_of_nonneg_left H7 (Real.sqrt_nonneg (Real.sqrt Δ))
  nlinarith only [H6,H8,Real.sq_sqrt (Real.sqrt_nonneg Δ)]

theorem rigidity_separated_coefficient_rate (K:ℕ) (errY errZ:ℝ):
    rigiditySeparatedCoefficient ((K:ℝ)+1) (6/((K:ℝ)+1)) errY errZ=
      (18*Real.sqrt (768*Real.exp 3)*Real.sqrt 6+12*Real.sqrt (768*Real.exp 3))/Real.sqrt ((K:ℝ)+1)+
      3*Real.sqrt (2304*Real.exp 3)*errY+Real.sqrt (1536*Real.exp 3)*errZ:=by
  have hA:0<(K:ℝ)+1:=by positivity
  have H:Real.sqrt ((K:ℝ)+1)≠0:=(Real.sqrt_pos.2 hA).ne'
  unfold rigiditySeparatedCoefficient
  rw [Real.sqrt_mul (by norm_num :0≤(6:ℝ)) ((K:ℝ)+1),Real.sqrt_mul (by norm_num :0≤(4:ℝ)) ((K:ℝ)+1)]
  rw [show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num :0≤(2:ℝ))]]
  have Hs:Real.sqrt ((K:ℝ)+1)/((K:ℝ)+1)=1/Real.sqrt ((K:ℝ)+1):=by
    apply (div_eq_div_iff hA.ne' H).mpr
    rw [←pow_two,Real.sq_sqrt hA.le,one_mul]
  calc
    _=(18*Real.sqrt (768*Real.exp 3)*Real.sqrt 6+12*Real.sqrt (768*Real.exp 3))*(Real.sqrt ((K:ℝ)+1)/((K:ℝ)+1))+
      3*Real.sqrt (2304*Real.exp 3)*errY+Real.sqrt (1536*Real.exp 3)*errZ:=by ring
    _=_:=by rw [Hs]; ring

theorem rigidity_large_K_small (ε:ℝ) (hε:0<ε):
    ∃ K:ℕ,0<K ∧ rigiditySeparatedCoefficient ((K:ℝ)+1) (6/((K:ℝ)+1)) 0 0*Real.sqrt 18≤ε:=by
  let B:=18*Real.sqrt (768*Real.exp 3)*Real.sqrt 6+12*Real.sqrt (768*Real.exp 3)
  obtain ⟨K,hK⟩:=exists_nat_gt ((B*Real.sqrt 18/ε)^2+1)
  have hK0:0<K:=by
    by_contra! H
    rw [Nat.eq_zero_of_le_zero H,Nat.cast_zero] at hK
    nlinarith [sq_nonneg (B*Real.sqrt 18/ε)]
  refine ⟨K,hK0,?_⟩
  rw [rigidity_separated_coefficient_rate]
  simp only [mul_zero,add_zero]
  change B/Real.sqrt ((K:ℝ)+1)*Real.sqrt 18≤ε
  have hS:0<Real.sqrt ((K:ℝ)+1):=by positivity
  have H1:B*Real.sqrt 18/ε≤Real.sqrt ((K:ℝ)+1):=by
    apply le_of_sq_le_sq _ hS.le
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have H2: B*Real.sqrt 18≤Real.sqrt ((K:ℝ)+1)*ε:=(div_le_iff₀ hε).mp H1
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hS).mpr
  linarith

end YangEvenCuts
