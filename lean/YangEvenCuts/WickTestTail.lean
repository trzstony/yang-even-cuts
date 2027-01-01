import YangEvenCuts.ConcentrationMoments

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι]

private theorem positive_tail_pointwise (v α L:ℝ) (hα:0<α) (hL:1≤L) :
    (max v 0)^2≤(2*L/α)^2+2/α^2*Real.exp (2*α*v-2*L) := by
  have hT:0≤2*L/α:=by positivity
  by_cases hv:v≤2*L/α
  · have hm:max v 0≤2*L/α:=max_le hv hT
    have hh:=pow_le_pow_left₀ (le_max_right v 0) hm 2
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hv':2*L/α<v:=lt_of_not_ge hv
    have hv0:0≤v:=hT.trans hv'.le
    rw [max_eq_left hv0]
    have hαv:2*L<α*v:=by
      have hh:2*L<v*α:=(div_lt_iff₀ hα).mp hv'
      linarith
    have hh:=Real.pow_div_factorial_le_exp (α*v) (by positivity) 2
    norm_num at hh
    have hpow:v^2≤(2/α^2)*Real.exp (α*v):=by
      calc
        _ = (2/α^2)*((α*v)^2/2):=by field_simp [hα.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    exact (hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))).trans
      (le_add_of_nonneg_left (by positivity))

theorem positive_second_of_expTest (p v:ι→ℝ) (hp:∀ i,0≤p i)
    (hn:∑ i,p i=1) (α L:ℝ) (hα:0<α) (hL:1≤L)
    (h:expMoment p v (2*α)≤Real.exp (2*L)) :
    ∑ i,p i*(max (v i) 0)^2≤(2*L/α)^2+2/α^2 := by
  have hE:∑ i,p i*Real.exp (2*α*v i-2*L)≤1:=by
    calc
      _ = Real.exp (-2*L)*expMoment p v (2*α):=by
        unfold expMoment
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [sub_eq_add_neg,Real.exp_add]
        ring
      _ ≤ Real.exp (-2*L)*Real.exp (2*L):=mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = 1:=by rw [←Real.exp_add,show -2*L+2*L=0 by ring,Real.exp_zero]
  calc
    _ ≤ ∑ i,p i*((2*L/α)^2+2/α^2*Real.exp (2*α*v i-2*L)) :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (positive_tail_pointwise (v i) α L hα hL) (hp i)
    _ = (2*L/α)^2+2/α^2*(∑ i,p i*Real.exp (2*α*v i-2*L)):=by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,←Finset.sum_mul,hn,one_mul,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (2*L/α)^2+2/α^2*1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity))
    _ = _ := by ring

theorem absolute_second_of_expTests (p v:ι→ℝ) (hp:∀ i,0≤p i)
    (hn:∑ i,p i=1) (α L:ℝ) (hα:0<α) (hL:1≤L)
    (h₁:expMoment p v (2*α)≤Real.exp (2*L))
    (h₂:expMoment p (fun i=>-v i) (2*α)≤Real.exp (2*L)) :
    ∑ i,p i*(v i)^2≤(4*L/α)^2 := by
  calc
    _ = ∑ i,(p i*(max (v i) 0)^2+p i*(max (-v i) 0)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi:0≤v i
      · rw [max_eq_left hi,max_eq_right (by linarith),zero_pow (by decide),mul_zero,add_zero]
      · rw [max_eq_right (by linarith),max_eq_left (by linarith),zero_pow (by decide),mul_zero,zero_add,neg_sq]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply (add_le_add (positive_second_of_expTest p v hp hn α L hα hL h₁)
        (positive_second_of_expTest p (fun i=>-v i) hp hn α L hα hL h₂)).trans
      have hl:1≤L^2:=by nlinarith
      apply (le_of_mul_le_mul_right _ (pow_pos hα 2))
      field_simp
      nlinarith


end
end YangEvenCuts
