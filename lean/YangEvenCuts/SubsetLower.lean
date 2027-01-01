import YangEvenCuts.SubsetUpper
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem subsetElem_lower_variance (s:Finset ι) (hs:4≤s.card) (t:ι→ℝ)
    (ht:∀ i∈s,0≤t i) (hsum:∑ i∈s,t i=1) (j:ℕ) (hj:2≤j) (hjn:j≤s.card):
    (s.card.choose j:ℝ)*(1/(s.card:ℝ))^j-subsetElem s t j≤
      (((s.card-2).choose (j-2):ℝ)*(1/((s.card-2:ℕ):ℝ))^(j-2))*subsetDeviation s (1/(s.card:ℝ)) t:=by
  let u:=fun i:ι=>if i∈s then t i else 0
  have hu:u∈subsetSimplex s 1:=by
    constructor
    · intro i
      by_cases hi:i∈s
      · have H:t i≤1:=by rw [←hsum]; exact Finset.single_le_sum (fun k hk=>ht k hk) hi
        simpa [u,hi] using And.intro (ht i hi) H
      · simp [u,hi]
    · have he:(∑ i∈s,u i)=∑ i∈s,t i:=Finset.sum_congr rfl (fun i hi=>by simp [u,hi])
      rw [he,hsum]
  let a:=1/(s.card:ℝ)
  let B:=((s.card-2).choose (j-2):ℝ)*(1/((s.card-2:ℕ):ℝ))^(j-2)
  have hden:0<((s.card-2:ℕ):ℝ):=by exact_mod_cast (show 0<s.card-2 by omega)
  have hB:0<B:=mul_pos (by exact_mod_cast Nat.choose_pos (by omega :j-2≤s.card-2)) (pow_pos (div_pos (by norm_num) hden) _)
  let F:=fun x:ι→ℝ=> -subsetElem s x j-B*subsetDeviation s a x
  have hF:Continuous F:=(subsetElem_continuous s j).neg.sub (continuous_const.mul (subsetDeviation_continuous s a))
  have hstep:∀ x∈subsetSimplex s 1,∀ i h:ι,i∈s→h∈s→x i≠x h→F x<F (subsetAverage x i h):=by
    intro x hx i h hi hh hne
    have hn:i≠h:=fun H=>hne (congrArg x H)
    let R:=(s.erase i).erase h
    have hh':h∈s.erase i:=Finset.mem_erase.mpr ⟨Ne.symm hn,hh⟩
    have hR:R.card=s.card-2:=by unfold R; rw [Finset.card_erase_of_mem hh',Finset.card_erase_of_mem hi]; omega
    have hRs:R⊆s:=Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hRn:R.Nonempty:=Finset.card_pos.mp (by omega)
    let m:=∑ k∈R,x k
    have hm0:0≤m:=Finset.sum_nonneg (fun k hk=>(hx.1 k).1)
    have hm1:m≤1:=by
      rw [←hx.2]
      exact Finset.sum_le_sum_of_subset_of_nonneg hRs (fun k _ _=>(hx.1 k).1)
    have H:=subsetElem_uniform_upper R m hRn hm0 x (fun k hk=>(hx.1 k).1) rfl (j-2)
    rw [hR] at H
    have hBbound:subsetElem R x (j-2)≤B:=H.trans (by
      unfold B
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hm1 (Nat.cast_nonneg _)) _)
    have hE:=subsetElemAverage s x i h hi hh hn j
    rw [ite_eq_left hj] at hE
    change _-_= (x i-x h)^2/4*subsetElem R x (j-2) at hE
    have hEbound:=mul_le_mul_of_nonneg_left hBbound (show 0≤(x i-x h)^2/4 by positivity)
    have hP:=subsetAverage_deviation s x i h hi hh hn a
    have HP:=congrArg (fun k:ℝ=>B*k) hP
    have hpos:=mul_pos hB (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    unfold F
    nlinarith only [hE,hEbound,HP,hpos]
  have hcongr:∀ u v:ι→ℝ,(∀ i∈s,u i=v i)→F u=F v:=by
    intro u v he
    unfold F subsetDeviation
    rw [subsetElem_congr s u v j he]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i hi]
  have hmax:=subset_simplex_uniform_max s 1 (Finset.card_pos.mp (by omega)) u hu F hF hstep hcongr
  have hD:subsetDeviation s a (fun _=>a)=0:=by simp [subsetDeviation]
  change F u≤F (fun _=>a) at hmax
  unfold F at hmax
  rw [subsetElem_const,hD,mul_zero,sub_zero] at hmax
  have he:subsetElem s t j=subsetElem s u j:=subsetElem_congr s t u j (fun i hi=>by simp [u,hi])
  have hd:subsetDeviation s a t=subsetDeviation s a u:=Finset.sum_congr rfl (fun i hi=>by simp [u,hi])
  change _-subsetElem s t j≤B*subsetDeviation s a t
  rw [he,hd]
  linarith only [hmax]

end YangEvenCuts
