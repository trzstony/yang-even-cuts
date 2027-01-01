import YangEvenCuts.SubsetRatio
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem subsetElem_scale (s:Finset ι) (t:ι→ℝ) (a:ℝ) (j:ℕ):
    subsetElem s (fun i=>a*t i) j=a^j*subsetElem s t j:=by
  unfold subsetElem
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hI).2]

theorem subset_remaining_center (s:Finset ι) (t:ι→ℝ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h)
    (hs:6≤s.card) (hsum:∑ k∈s,t k=1):
    let R:=(s.erase i).erase h
    let m:=∑ k∈R,t k
    let d:=Real.sqrt (subsetDeviation s (1/(s.card:ℝ)) t)
    |m-(1-2/(s.card:ℝ))|≤2*d ∧
      subsetDeviation R (m/(R.card:ℝ)) t≤d^2:=by
  let R:=(s.erase i).erase h
  let m:=∑ k∈R,t k
  let a:=1/(s.card:ℝ)
  let d:=Real.sqrt (subsetDeviation s a t)
  have hd:0≤subsetDeviation s a t:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hd2:d^2=subsetDeviation s a t:=Real.sq_sqrt hd
  have hd0:0≤d:=Real.sqrt_nonneg _
  have hpoint (k:ι) (hk:k∈s):|t k-a|≤d:=by
    apply le_of_sq_le_sq _ hd0
    rw [sq_abs,hd2]
    exact Finset.single_le_sum (fun k _=>sq_nonneg (t k-a)) hk
  have hh':h∈s.erase i:=Finset.mem_erase.mpr ⟨Ne.symm hne,hh⟩
  have H1:=Finset.sum_erase_add s t hi
  have H2:=Finset.sum_erase_add (s.erase i) t hh'
  rw [hsum] at H1
  change m+t h=∑ k∈s.erase i,t k at H2
  have hm:m=1-t i-t h:=by linarith
  have hmass:m-(1-2/(s.card:ℝ))= -(t i-a)-(t h-a):=by unfold a; rw [hm]; ring
  have hmass2:|m-(1-2/(s.card:ℝ))|≤2*d:=by
    rw [hmass,show -(t i-a)-(t h-a)= -((t i-a)+(t h-a)) by ring,abs_neg]
    exact (abs_add_le _ _).trans (by linarith only [hpoint i hi,hpoint h hh])
  have hR:R.card=s.card-2:=by unfold R; rw [Finset.card_erase_of_mem hh',Finset.card_erase_of_mem hi]; omega
  have hR0:0<(R.card:ℝ):=by exact_mod_cast (show 0<R.card by omega)
  let b:=m/(R.card:ℝ)
  have hdev:subsetDeviation R a t=subsetDeviation R b t+(R.card:ℝ)*(b-a)^2:=by
    have H:∑ k∈R,(t k-b)=0:=by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      change m-(R.card:ℝ)*b=0
      unfold b; field_simp; ring
    unfold subsetDeviation
    have he (k:ι):(t k-a)^2=(t k-b)^2+2*(b-a)*(t k-b)+(b-a)^2:=by ring
    conv_lhs=>simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,H,mul_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  have hsmall:subsetDeviation R a t≤subsetDeviation s a t:=Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) (fun _ _ _=>sq_nonneg _)
  refine ⟨hmass2,?_⟩
  change subsetDeviation R b t≤d^2
  rw [hd2]
  linarith only [hdev,hsmall,mul_nonneg (Nat.cast_nonneg R.card) (sq_nonneg (b-a))]

theorem subsetElem_renormalize (s:Finset ι) (t:ι→ℝ) (hs:4≤s.card) (ht:∀ i∈s,0≤t i)
    (m:ℝ) (hm:0<m) (hsum:∑ i∈s,t i=m) (j:ℕ) (hj:j≤s.card):
    let flat:ℝ:=(s.card.choose j:ℝ)*(m/(s.card:ℝ))^j
    0≤1-subsetElem s t j/flat ∧
    1-subsetElem s t j/flat≤2*Real.exp 2*(j:ℝ)^2*subsetDeviation s (m/(s.card:ℝ)) t/m^2:=by
  let u:=fun i:ι=>t i/m
  let a:=1/(s.card:ℝ)
  let E:ℝ:=(s.card.choose j:ℝ)*a^j
  let flat:ℝ:=(s.card.choose j:ℝ)*(m/(s.card:ℝ))^j
  have hu:∀ i∈s,0≤u i:=fun i hi=>div_nonneg (ht i hi) hm.le
  have husum:∑ i∈s,u i=1:=by unfold u; rw [←Finset.sum_div,hsum,div_self hm.ne']
  have H:=subsetElem_relative s hs u hu husum j hj
  have he0:0<E:=mul_pos (by exact_mod_cast Nat.choose_pos hj) (by unfold a; positivity)
  have hscale:subsetElem s u j=(m⁻¹)^j*subsetElem s t j:=by
    have hfun:u=(fun i=>m⁻¹*t i):=by funext i; unfold u; rw [div_eq_mul_inv,mul_comm]
    rw [hfun,subsetElem_scale]
  have hflat:flat=m^j*E:=by unfold flat E a; rw [show m/(s.card:ℝ)=m*(1/(s.card:ℝ)) by ring,mul_pow]; ring
  have hpot:subsetDeviation s a u=(subsetDeviation s (m/(s.card:ℝ)) t)/m^2:=by
    unfold subsetDeviation
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←div_pow]
    congr 1
    unfold u a
    field_simp
  change (0≤1-subsetElem s u j/E)∧_ at H
  rw [hscale] at H
  have heq:(m⁻¹)^j*subsetElem s t j/E=subsetElem s t j/flat:=by
    rw [hflat,inv_pow]
    field_simp [pow_ne_zero _ hm.ne',he0.ne']
  rw [heq] at H
  refine ⟨H.1,?_⟩
  have HH:=H.2
  change _≤2*Real.exp 2*(j:ℝ)^2*subsetDeviation s a u at HH
  rw [hpot] at HH
  convert HH using 1
  ring

theorem subset_mass_power (u d:ℝ) (hu:0≤u) (hd:0≤d) (h:|u-1|≤d) (j:ℕ):
    |u^j-1|≤d*(j:ℝ)*Real.exp ((j:ℝ)*d):=by
  have H:=abs_pow_sub_pow_le (a:=u) (b:=1) (n:=j)
  rw [one_pow,abs_of_nonneg hu,abs_one] at H
  have hmax:max u 1≤1+d:=max_le (by linarith [(abs_le.mp h).2]) (by linarith)
  have hM:0≤max u 1:=le_trans zero_le_one (le_max_right _ _)
  have hpow:(max u 1)^(j-1)≤Real.exp ((j:ℝ)*d):=by
    have H1:=pow_le_pow_left₀ hM (hmax.trans (by simpa [add_comm] using Real.add_one_le_exp d)) (j-1)
    rw [←Real.exp_nat_mul] at H1
    apply H1.trans
    apply Real.exp_le_exp.mpr
    have H2:((j-1:ℕ):ℝ)≤j:=Nat.cast_le.mpr (Nat.sub_le _ _)
    exact mul_le_mul_of_nonneg_right H2 hd
  exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hpow (by positivity) (by positivity))

end YangEvenCuts
