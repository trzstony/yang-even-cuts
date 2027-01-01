import YangEvenCuts.SubsetContractPowerBound
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 700000
variable {n:ℕ}

noncomputable def subsetFlat (n j:ℕ):ℝ:=(n.choose j:ℝ)*(1/(n:ℝ))^j

theorem subsetFlat_neighbor (n j:ℕ) (hj:j<n):
    subsetFlat n (j+1)/subsetFlat n j=((n:ℝ)-(j:ℝ))/((n:ℝ)*((j:ℝ)+1)):=by
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hc:0<(n.choose j:ℝ):=by exact_mod_cast Nat.choose_pos hj.le
  have H:=congrArg (fun k:ℕ=>(k:ℝ)) (Nat.choose_succ_right_eq n j)
  push_cast [Nat.cast_sub hj.le] at H
  unfold subsetFlat
  rw [pow_succ]
  field_simp
  nlinarith only [H]

theorem subsetPowerScale_relative (t:Fin n→ℝ) (j:ℕ) (hj:j<n) (he:0<subsetElem Finset.univ t j)
    (he':0≤subsetElem Finset.univ t (j+1)) (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2)
    (hprev:0≤1-subsetElem Finset.univ t j/subsetFlat n j)
    (hprev':1-subsetElem Finset.univ t j/subsetFlat n j≤ε)
    (hnext:0≤1-subsetElem Finset.univ t (j+1)/subsetFlat n (j+1))
    (hnext':1-subsetElem Finset.univ t (j+1)/subsetFlat n (j+1)≤ε):
    let D:=((j:ℝ)+1)*((n:ℝ)-(j:ℝ))/(n:ℝ)
    let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
    |d^2/D-1|≤2*ε:=by
  let D:=((j:ℝ)+1)*((n:ℝ)-(j:ℝ))/(n:ℝ)
  let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
  let E:=subsetElem Finset.univ t j
  let F:=subsetElem Finset.univ t (j+1)
  let e:=subsetFlat n j
  let f:=subsetFlat n (j+1)
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hjc:(j:ℝ)<(n:ℝ):=by exact_mod_cast hj
  have hD:0<D:=by unfold D; positivity
  have he0:0<e:=by
    unfold e subsetFlat
    have hh:0<(n.choose j:ℝ):=by exact_mod_cast Nat.choose_pos hj.le
    positivity
  have hf0:0<f:=by
    unfold f subsetFlat
    have hh:0<(n.choose (j+1):ℝ):=by exact_mod_cast Nat.choose_pos (by omega:j+1≤n)
    positivity
  have hratio:f/e=((n:ℝ)-(j:ℝ))/((n:ℝ)*((j:ℝ)+1)):=subsetFlat_neighbor n j hj
  have hds:d^2=((j:ℝ)+1)^2*(F/E):=by
    unfold d
    rw [mul_pow,Real.sq_sqrt (div_nonneg he' he.le)]
    push_cast
    ring
  have hrel:d^2/D=(F/f)/(E/e):=by
    rw [hds]
    unfold D
    have H:= (div_eq_iff he0.ne').mp hratio
    have J:((n:ℝ)*((j:ℝ)+1))*f=((n:ℝ)-(j:ℝ))*e:=by
      field_simp at H
      linarith only [H]
    field_simp [show E≠0 from he.ne',show e≠0 from he0.ne',show f≠0 from hf0.ne',show (n:ℝ)-(j:ℝ)≠0 from (sub_pos.mpr hjc).ne']
    linear_combination F*J
  change |d^2/D-1|≤_
  rw [hrel,div_sub_one (div_ne_zero he.ne' he0.ne'),abs_div,abs_of_pos (div_pos he he0)]
  apply (div_le_iff₀ (div_pos he he0)).2
  change 0≤1-E/e at hprev
  change 1-E/e≤ε at hprev'
  change 0≤1-F/f at hnext
  change 1-F/f≤ε at hnext'
  have h1:|F/f-E/e|≤ε:=abs_le.mpr ⟨by linarith,by linarith⟩
  have h2:1/2≤E/e:=by linarith
  exact h1.trans (by nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0≤2*ε by positivity)])

end YangEvenCuts
