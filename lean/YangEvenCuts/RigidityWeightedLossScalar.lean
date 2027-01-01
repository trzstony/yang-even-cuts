import YangEvenCuts.RigiditySeparatedLoss
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 650000

theorem rigidity_weight_loss (x:ℝ) (hx:0≤x):
    (1/9:ℝ)*min 1 x≤1-Real.exp (-x/8):=by
  have H:=Real.add_one_le_exp (x/8)
  have hp:0<1+x/8:=by positivity
  have HH:Real.exp (-x/8)≤(1+x/8)⁻¹:=by
    rw [show -x/8= -(x/8) by ring,Real.exp_neg]
    simpa only [one_div] using div_le_div_of_nonneg_left (show 0≤(1:ℝ) by norm_num) hp (by linarith only [H])
  have H1:1-(1+x/8)⁻¹=x/(8+x):=by field_simp <;> ring
  have HW:(1/9:ℝ)*min 1 x≤x/(8+x):=by
    apply (le_div_iff₀ (by positivity)).mpr
    by_cases h:x≤1
    · rw [min_eq_right h]
      nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
    · rw [min_eq_left (le_of_not_ge h)]
      linarith
  linarith only [HW,HH,H1]

theorem rigidity_weighted_loss_sum (m:ℕ) (lam:ℝ) (hlam:0≤lam)
    (y z:ℕ→ℝ) (hy:∀ j,0≤y j) (hz:∀ j,0≤z j)
    (hy1:∑ j∈Finset.range m,(y j)^2=1) (hz1:∑ j∈Finset.range m,(z j)^2=1)
    (Δ:ℝ) (H:1-Δ≤∑ j∈Finset.range m,Real.exp (-lam*(j:ℝ)/8)*y j*z j):
    (1/9:ℝ)*(∑ j∈Finset.range m,min 1 (lam*(j:ℝ))*((y j)^2+(z j)^2))≤2*Δ:=by
  have H1:2*(∑ j∈Finset.range m,Real.exp (-lam*(j:ℝ)/8)*y j*z j)≤
      ∑ j∈Finset.range m,Real.exp (-lam*(j:ℝ)/8)*((y j)^2+(z j)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have H:=mul_nonneg (Real.exp_nonneg (-lam*(j:ℝ)/8)) (sq_nonneg (y j-z j))
    nlinarith only [H]
  have H2:∑ j∈Finset.range m,((y j)^2+(z j)^2)=2:=by rw [Finset.sum_add_distrib,hy1,hz1]; norm_num
  have H3:∑ j∈Finset.range m,(1-Real.exp (-lam*(j:ℝ)/8))*((y j)^2+(z j)^2)≤2*Δ:=by
    simp only [sub_mul,Finset.sum_sub_distrib,one_mul,H2]
    linarith only [H,H1]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j hj=>?_)).trans H3
  have H4:=rigidity_weight_loss (lam*(j:ℝ)) (by positivity)
  rw [←neg_mul] at H4
  exact (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right H4 (by positivity))

end YangEvenCuts
