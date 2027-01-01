import YangEvenCuts.InverseLocalSpectrum
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

/-- Product eigenvalues of the true tensor Gram. -/
noncomputable def inverseProductEigenvalue (v:Fin n→Fin 4→ℝ) (k:Fin n→Fin 4):ℝ:=∏ i:Fin n,v i (k i)

theorem inverseProduct_gap (v:Fin n→Fin 4→ℝ) (m:(Fin n→Fin 4)→ℝ) (κ ε:ℝ)
    (hκ:0≤κ) (hκ1:κ<1) (hε:0≤ε) (hε1:ε<1-κ)
    (hv:∀ i k,0≤v i k ∧ v i k≤1) (hsmall:∀ i k,k≠0→v i k≤κ)
    (hm:∀ k,0≤m k) (hm1:∑ k,m k=1)
    (hnear:1-ε≤∑ k,inverseProductEigenvalue v k*m k):
    let E:=∑ k,inverseProductEigenvalue v k*m k
    let P:=∏ i:Fin n,v i 0
    (∀ i,κ<v i 0) ∧ 1-ε≤P ∧
    (1-κ)*(1-m (fun _=>0))≤1-E ∧
    (∑ i:Fin n,(1-v i 0))≤ε/(1-ε):=by
  let E:=∑ k,inverseProductEigenvalue v k*m k
  let P:=∏ i:Fin n,v i 0
  have hprod0 (k:Fin n→Fin 4):0 ≤ inverseProductEigenvalue v k:=Finset.prod_nonneg (fun i _=>(hv i (k i)).1)
  have hprod1 (k:Fin n→Fin 4):inverseProductEigenvalue v k≤1:=Finset.prod_le_one₀ (fun i _=>(hv i (k i)).1) (fun i _=>(hv i (k i)).2)
  have htake (k:Fin n→Fin 4) (i:Fin n):inverseProductEigenvalue v k≤v i (k i):=by
    unfold inverseProductEigenvalue
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (hv i (k i)).1 (Finset.prod_le_one₀ (fun j _=>(hv j (k j)).1) (fun j _=>(hv j (k j)).2))
  have htop (i:Fin n):κ<v i 0:=by
    by_contra! H
    have he:E≤κ:=by
      calc
        _≤∑ k,κ*m k:=Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right ((htake k i).trans (by
          by_cases hk:k i=0
          · rw [hk]; exact H
          · exact hsmall i (k i) hk)) (hm k))
        _=κ:=by rw [←Finset.mul_sum,hm1,mul_one]
    linarith
  have hdom (k:Fin n→Fin 4):inverseProductEigenvalue v k≤P:=Finset.prod_le_prod₀ (fun i _=>(hv i (k i)).1) (fun i _=>by
    by_cases hi:k i=0
    · rw [hi]
    · exact (hsmall i (k i) hi).trans (htop i).le)
  have hEP:E≤P:=by
    calc
      _≤∑ k,P*m k:=Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (hdom k) (hm k))
      _=P:=by rw [←Finset.mul_sum,hm1,mul_one]
  have hP:1-ε≤P:=hnear.trans hEP
  let k0:Fin n→Fin 4:=fun _=>0
  have hloss:(1-κ)*(1-m k0)≤1-E:=by
    have hother (k:Fin n→Fin 4) (hk:k≠k0):inverseProductEigenvalue v k≤κ:=by
      have h:∃ i,k i≠0:=by by_contra! H; exact hk (funext H)
      obtain ⟨i,hi⟩:=h
      exact (htake k i).trans (hsmall i _ hi)
    have hsum:E≤∑ k,if k=k0 then m k else κ*m k:=by
      apply Finset.sum_le_sum
      intro k hk
      split_ifs with he
      · exact mul_le_of_le_one_left (hm k) (hprod1 k)
      · exact mul_le_mul_of_nonneg_right (hother k he) (hm k)
    have hsum':(∑ k,if k=k0 then m k else κ*m k)=m k0+κ*(1-m k0):=by
      classical
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ k0)]
      rw [ite_eq_left rfl]
      have hinner:(∑ k∈Finset.univ.erase k0,(if k=k0 then m k else κ*m k))=∑ k∈Finset.univ.erase k0,κ*m k:=by
        apply Finset.sum_congr rfl
        intro k hk
        rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
      rw [hinner,←Finset.mul_sum,show (∑ k∈Finset.univ.erase k0,m k)=1-m k0 by
        have hh:=Finset.sum_erase_add Finset.univ m (Finset.mem_univ k0)
        rw [hm1] at hh
        linarith]
      ring
    rw [hsum'] at hsum
    nlinarith only [hsum]
  have hpos (i:Fin n):0<v i 0:=hκ.trans_lt (htop i)
  have hP0:0<P:=Finset.prod_pos (fun i _=>hpos i)
  have hε0:0<1-ε:=by linarith
  have hlog:∑ i:Fin n,(1-v i 0)≤ -Real.log P:=by
    unfold P
    rw [Real.log_prod (fun i _=>(hpos i).ne'),←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    linarith only [Real.log_le_sub_one_of_pos (hpos i)]
  have hlog2: -Real.log P≤ε/(1-ε):=by
    have h:=Real.log_le_log hε0 hP
    have H:=Real.one_sub_inv_le_log_of_pos hε0
    have hh:(1-ε)⁻¹-1=ε/(1-ε):=by field_simp; ring
    linarith only [h,H,hh]
  exact ⟨htop,hP,hloss,hlog.trans hlog2⟩

end YangEvenCuts
