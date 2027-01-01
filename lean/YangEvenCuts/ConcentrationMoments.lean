import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact finite spectral-distribution estimates used in Lemma 4.2. -/
namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι]

noncomputable def expMoment (p d:ι→ℝ) (t:ℝ) : ℝ :=
  ∑ i, p i*Real.exp (t*d i)

theorem expMoment_ge_one (p d:ι→ℝ) (hp:∀ i,0≤p i)
    (hn:∑ i,p i=1) (hc:∑ i,p i*d i=0) (t:ℝ) :
    1≤expMoment p d t := by
  have h := Finset.sum_le_sum (fun i (_:i∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*d i)) (hp i))
  have he : (∑ i,p i*(t*d i+1))=1 := by
    simp_rw [mul_add,mul_one,← mul_assoc,mul_comm (p _ ) t,mul_assoc]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hc,hn,mul_zero,zero_add]
  rw [he] at h
  exact h

theorem absolute_exp_of_product (p d:ι→ℝ) (hp:∀ i,0≤p i)
    (hn:∑ i,p i=1) (hc:∑ i,p i*d i=0) (t:ℝ) (ht:0≤t)
    (hprod:expMoment p d t*expMoment p d (-t)≤4) :
    ∑ i,p i*Real.exp (t*|d i|)≤8 := by
  have h1 := expMoment_ge_one p d hp hn hc t
  have h2 := expMoment_ge_one p d hp hn hc (-t)
  have h1' : expMoment p d t≤4 := by nlinarith
  have h2' : expMoment p d (-t)≤4 := by nlinarith
  have h (i:ι) : p i*Real.exp (t*|d i|)≤
      p i*Real.exp (t*d i)+p i*Real.exp ((-t)*d i) := by
    rcases le_total 0 (d i) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (mul_nonneg (hp i) (Real.exp_nonneg _))
    · rw [abs_of_nonpos h,mul_neg,← neg_mul]; exact le_add_of_nonneg_left (mul_nonneg (hp i) (Real.exp_nonneg _))
  have hh := Finset.sum_le_sum (fun i (_:i∈Finset.univ) => h i)
  rw [Finset.sum_add_distrib] at hh
  change _ ≤ expMoment p d t+expMoment p d (-t) at hh
  exact hh.trans (by linarith)

theorem polynomial_moment_of_absolute_exp (p d:ι→ℝ) (hp:∀ i,0≤p i)
    (t C:ℝ) (ht:0<t) (h:∑ i,p i*Real.exp (t*|d i|)≤C) (k:ℕ) :
    ∑ i,p i*|d i|^k≤(k.factorial:ℝ)*C/t^k := by
  have htk : 0<t^k := pow_pos ht _
  apply (le_div_iff₀ htk).mpr
  calc
    _ = ∑ i,p i*(t*|d i|)^k := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [mul_pow]; ring
    _ ≤ ∑ i,(k.factorial:ℝ)*(p i*Real.exp (t*|d i|)) := by
      apply Finset.sum_le_sum; intro i _
      have hi := Real.pow_div_factorial_le_exp (t*|d i|) (show 0≤t*|d i| by positivity) k
      have hk : 0<(k.factorial:ℝ) := by positivity
      have hh := (div_le_iff₀ hk).mp hi
      calc
        _ ≤ p i*(Real.exp (t*|d i|)*(k.factorial:ℝ)) := mul_le_mul_of_nonneg_left hh (hp i)
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h (by positivity)

theorem centered_second_fourth_moments (p d:ι→ℝ) (hp:∀ i,0≤p i)
    (hn:∑ i,p i=1) (hc:∑ i,p i*d i=0) (t:ℝ) (ht:0<t)
    (hprod:expMoment p d t*expMoment p d (-t)≤4) :
    (∑ i,p i*(d i)^2)≤16/t^2 ∧ (∑ i,p i*(d i)^4)≤192/t^4 := by
  have h := absolute_exp_of_product p d hp hn hc t ht.le hprod
  have h2 := polynomial_moment_of_absolute_exp p d hp t 8 ht h 2
  have h4 := polynomial_moment_of_absolute_exp p d hp t 8 ht h 4
  have hfour (r:ℝ) : |r|^4=r^4 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,pow_mul,sq_abs]
  simp only [sq_abs] at h2
  simp only [hfour] at h4
  norm_num [Nat.factorial] at h2 h4
  exact ⟨h2,h4⟩

end
end YangEvenCuts
