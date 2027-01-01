import YangEvenCuts.TransportY
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 400000
variable {n:ℕ}

theorem transport_binomial_squares (n:ℕ) (a:ℝ) (ha:0≤a) (ha1:a≤1):
    ∑ h∈Finset.range (n+1),(transportBinomWeight n h a)^2=1:=by
  have H:=add_pow a (1-a) n
  rw [show a+(1-a)=1 by ring,one_pow] at H
  calc
    _=∑ h∈Finset.range (n+1),a^h*(1-a)^(n-h)*(n.choose h:ℝ):=by
      apply Finset.sum_congr rfl
      intro h hh
      unfold transportBinomWeight
      rw [Real.sq_sqrt (by positivity)]
      ring
    _=1:=H.symm

theorem transportY_norm (w:Form (2*n) 2) (b:ℕ) (hb:b≤n) (K u:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x) (hnx:‖x‖≤1):
    ‖transportY w b K u x‖≤1:=by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,transportY_norm_sq w b K u x hx]
  have ha:0≤(b:ℝ)/n:=by positivity
  have ha1:(b:ℝ)/n≤1:=by
    by_cases hn:n=0
    · simp [hn]
    · exact (div_le_iff₀ (by positivity : 0<(n:ℝ))).2 (by simpa only [one_mul] using (show (b:ℝ)≤n by exact_mod_cast hb))
  calc
    _≤∑ h∈transportYSupport n b K,(transportBinomWeight n h ((b:ℝ)/n))^2:=
      Finset.sum_le_sum (fun h hh=>pow_le_pow_left₀ (norm_nonneg _) (transportYComponent_norm w b h u x hnx) 2)
    _≤∑ h∈Finset.range (n+1),(transportBinomWeight n h ((b:ℝ)/n))^2:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · unfold transportYSupport; exact Finset.filter_subset _ _
      · exact fun _ _ _=>sq_nonneg _
    _=1:=transport_binomial_squares n _ ha ha1

theorem transportY_even (w:Form (2*n) 2) (b:ℕ) (K u:ℝ) (x:PlaneFock n)
    (hx:gradeProject (2*n) (2*b) x=x):IsEvenFock (transportY w b K u x):=by
  intro S hs
  unfold transportY
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro h hh
  have he:=congrArg (fun z:PlaneFock n=>z S) (transportYComponent_grade w b h u x hx)
  have hS:S.card≠2*h:=by intro hS; exact hs ⟨h,by omega⟩
  rw [gradeProject_apply,if_neg hS] at he
  exact he.symm

end YangEvenCuts
