import YangEvenCuts.StringReverse
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000

theorem string_loss_prod (k:ℕ) (a:ℕ→ℝ)
    (ha:∀ i<k,0≤a i∧a i≤1):
    1-(∏ i∈Finset.range k,a i)≤∑ i∈Finset.range k,(1-a i):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have hP:0≤∏ i∈Finset.range k,a i:=Finset.prod_nonneg (fun i hi=>(ha i (by have H:=Finset.mem_range.mp hi; omega)).1)
    have hP1:∏ i∈Finset.range k,a i≤1:=Finset.prod_le_one₀ (fun i hi=>(ha i (by have H:=Finset.mem_range.mp hi; omega)).1) (fun i hi=>(ha i (by have H:=Finset.mem_range.mp hi; omega)).2)
    rw [Finset.prod_range_succ,Finset.sum_range_succ]
    have H:=ih (fun i hi=>ha i (by omega))
    have HA:=ha k (by omega)
    nlinarith only [H,mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr HA.2)]

theorem string_loss_log (k:ℕ) (a:ℕ→ℝ) (ha:∀ i<k,0<a i):
    ∑ i∈Finset.range k,(1-a i)≤-Real.log (∏ i∈Finset.range k,a i):=by
  have H:∑ i∈Finset.range k,(1-a i)≤∑ i∈Finset.range k,-Real.log (a i):=by
    apply Finset.sum_le_sum
    intro i hi
    linarith only [Real.log_le_sub_one_of_pos (ha i (Finset.mem_range.mp hi))]
  rw [Finset.sum_neg_distrib,←Real.log_prod (fun i hi=>(ha i (Finset.mem_range.mp hi)).ne')] at H
  exact H

theorem string_loss_select (k:ℕ) (hk:0<k) (a:ℕ→ℝ) (ha:∀ i<k,0<a i):
    ∃ i<k,1-a i≤-Real.log (∏ i∈Finset.range k,a i)/(k:ℝ):=by
  by_contra! H
  have HH:∑ i∈Finset.range k,(-Real.log (∏ i∈Finset.range k,a i)/(k:ℝ))<∑ i∈Finset.range k,(1-a i):=by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0,Finset.mem_range.mpr hk⟩
    · exact fun i hi=>H i (Finset.mem_range.mp hi)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm,div_mul_cancel₀ _ (by positivity)] at HH
  linarith only [HH,string_loss_log k a ha]

theorem string_loss_growth (m:ℕ) (L C ε:ℝ) (hC:1≤C) (hε:0≤ε) (a:ℕ→ℝ)
    (h0:a 0≤ε) (ha:∀ i<m,a (i+1)≤C*a i):
    (∀ i≤m,a i≤C^i*ε)∧∑ i∈Finset.range m,a i≤(m:ℝ)*C^m*ε:=by
  have H:∀ i≤m,a i≤C^i*ε:=by
    intro i
    induction i with
    | zero=>intro _; simpa using h0
    | succ i ih=>
      intro hi
      have H:=ha i (by omega)
      exact H.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans_eq (by rw [pow_succ]; ring))
  refine ⟨H,?_⟩
  calc
    _≤∑ i∈Finset.range m,C^m*ε:=by
      apply Finset.sum_le_sum
      intro i hi
      exact (H i (Finset.mem_range.mp hi).le).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Finset.mem_range.mp hi).le) hε)
    _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

theorem string_loss_growth_exp (m:ℕ) (s C:ℝ) (hs:0<s) (hC:0≤C):
    (1+C/s)^m≤Real.exp ((m:ℝ)*C/s):=by
  have H:1+C/s≤Real.exp (C/s):=by simpa [add_comm] using Real.add_one_le_exp (C/s)
  refine (pow_le_pow_left₀ (by positivity) H m).trans_eq ?_
  rw [←Real.exp_nat_mul]
  congr 1
  ring

end YangEvenCuts
