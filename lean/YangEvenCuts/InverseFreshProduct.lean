import YangEvenCuts.MajoranaRepeatBound
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverse_fresh_product_deficit (m:ℕ) (hm:0< m) (S:Finset ℕ) (hS:S⊆Finset.range m)
    (u:ℝ) (F:ℕ→ℝ) (δ:ℝ) (hu:0< u) (hu1:u ≤ 1) (hhalf:1/2 ≤ u)
    (hF:∀ j∈Finset.range m,0 ≤ F j ∧ F j ≤ 1)
    (hδ:∀ j∈S,δ ≤ 1-F j)
    (hprod:u^(4*m) ≤ ∏ j∈Finset.range m,F j):
    δ*(S.card:ℝ)/(8*m) ≤ 1-u:=by
  have hupper:∏ j∈Finset.range m,F j ≤ ∏ j∈Finset.range m,(if j∈S then Real.exp (-δ) else 1):=by
    apply Finset.prod_le_prod₀ (fun j hj=>(hF j hj).1)
    intro j hj
    by_cases H:j∈S
    · rw [if_pos H]
      linarith [hδ j H,Real.add_one_le_exp (-δ)]
    · rw [if_neg H]
      exact (hF j hj).2
  have he:∏ j∈Finset.range m,(if j∈S then Real.exp (-δ) else 1)=Real.exp (-δ*(S.card:ℝ)):=by
    rw [←Finset.prod_filter]
    have hfilter:(Finset.range m).filter (fun j=>j∈S)=S:=by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hS h,h⟩⟩
    rw [hfilter,Finset.prod_const,←Real.exp_nat_mul]
    congr 1
    ring
  rw [he] at hupper
  have H:=Real.log_le_log (pow_pos hu _) (hprod.trans hupper)
  rw [Real.log_pow,Real.log_exp] at H
  push_cast at H
  have hlog: -Real.log u ≤ 2*(1-u):=by
    have H:=Real.one_sub_inv_le_log_of_pos hu
    have he:(1-u)/u ≤ 2*(1-u):=by
      rw [div_le_iff₀ hu]
      nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ 2*u-1 by linarith)]
    have he':1-u⁻¹= -(1-u)/u:=by field_simp; ring
    rw [he',neg_div] at H
    linarith
  apply (div_le_iff₀ (by positivity : 0<8*(m:ℝ))).2
  nlinarith only [H,mul_le_mul_of_nonneg_right hlog (show 0 ≤ (m:ℝ) by positivity)]

end YangEvenCuts
