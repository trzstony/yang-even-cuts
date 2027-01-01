import YangEvenCuts.MajoranaSmallAngleEndpoint
import Mathlib.Data.Nat.Choose.Sum

namespace YangEvenCuts
open scoped BigOperators

noncomputable def primitiveBinomialMass (n:ℕ) (t:ℝ) (j:ℕ) : ℝ :=
  (n.choose j:ℝ)*t^j*(1-t)^(n-j)

theorem primitiveBinomialMass_nonneg (n:ℕ) (t:ℝ) (ht:0≤t) (ht1:t≤1) (j:ℕ) :
    0≤primitiveBinomialMass n t j := by unfold primitiveBinomialMass; positivity

theorem primitiveBinomial_mgf (n:ℕ) (t z:ℝ) :
    ∑ j∈Finset.range (n+1),primitiveBinomialMass n t j*z^j=(1+t*(z-1))^n := by
  rw [show 1+t*(z-1)=t*z+(1-t) by ring,add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  unfold primitiveBinomialMass
  rw [mul_pow]
  ring

theorem primitiveBinomial_sum (n:ℕ) (t:ℝ) :
    ∑ j∈Finset.range (n+1),primitiveBinomialMass n t j=1 := by
  have hh:=primitiveBinomial_mgf n t 1
  simpa using hh

theorem primitiveBinomial_mgf_bound (n:ℕ) (t z:ℝ) (ht:0≤t) (ht1:t≤1) (hz:0<z) :
    ∑ j∈Finset.range (n+1),primitiveBinomialMass n t j*z^j≤Real.exp ((n:ℝ)*t*(z-1)) := by
  rw [primitiveBinomial_mgf]
  have hbase:0≤1+t*(z-1):=by nlinarith [mul_nonneg ht hz.le]
  have he:=pow_le_pow_left₀ hbase (show 1+t*(z-1)≤Real.exp (t*(z-1)) by simpa only [add_comm] using Real.add_one_le_exp (t*(z-1))) n
  rw [← Real.exp_nat_mul] at he
  convert he using 1 <;> ring

theorem primitiveBinomial_upperTail (n:ℕ) (t:ℝ) (ht:0≤t) (ht1:t≤1) :
    ∑ j∈(Finset.range (n+1)).filter (fun j:ℕ=>3*((n:ℝ)*t)/2≤(j:ℝ)),primitiveBinomialMass n t j≤
      Real.exp (-(n:ℝ)*t/12) := by
  let S:Finset ℕ:=(Finset.range (n+1)).filter (fun j:ℕ=>3*((n:ℝ)*t)/2≤(j:ℝ))
  let μ:ℝ:=(n:ℝ)*t
  let z:ℝ:=3/2
  have hμ:0≤μ:=by unfold μ; positivity
  have hz:0<z:=by norm_num [z]
  have hlog:7/18≤Real.log z:=by
    have h:=Real.le_log_one_add_of_nonneg (x:=(1:ℝ)/2) (by norm_num)
    norm_num [z] at h ⊢
    linarith
  have hmark:Real.exp (3*μ/2*Real.log z)*(∑ j∈S,primitiveBinomialMass n t j)≤
      ∑ j∈Finset.range (n+1),primitiveBinomialMass n t j*z^j:=by
    rw [Finset.mul_sum]
    have hsub:S⊆Finset.range (n+1):=Finset.filter_subset _ _
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>mul_nonneg (primitiveBinomialMass_nonneg n t ht ht1 _) (pow_nonneg hz.le _)))
    apply Finset.sum_le_sum
    intro j hj
    have he:3*μ/2≤(j:ℝ):=(Finset.mem_filter.mp hj).2
    have hlg:0≤Real.log z:=by linarith
    have he':Real.exp (3*μ/2*Real.log z)≤z^j:=by
      rw [← Real.exp_log (pow_pos hz j),Real.log_pow]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hlg)
    calc
      _ ≤ z^j*primitiveBinomialMass n t j:=mul_le_mul_of_nonneg_right he' (primitiveBinomialMass_nonneg n t ht ht1 j)
      _ = _:=mul_comm _ _
  have hb:=hmark.trans (primitiveBinomial_mgf_bound n t z ht ht1 hz)
  change Real.exp (3*μ/2*Real.log z)*(∑ j∈S,primitiveBinomialMass n t j)≤Real.exp (μ*(z-1)) at hb
  have hdiv:∑ j∈S,primitiveBinomialMass n t j≤Real.exp (μ*(z-1))/Real.exp (3*μ/2*Real.log z):=
    (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hb)
  rw [← Real.exp_sub] at hdiv
  apply hdiv.trans
  apply Real.exp_le_exp.mpr
  have he:=mul_le_mul_of_nonneg_left hlog hμ
  norm_num [z] at he ⊢
  linarith

theorem primitiveBinomial_lowerTail (n:ℕ) (t:ℝ) (ht:0≤t) (ht1:t≤1) :
    ∑ j∈(Finset.range (n+1)).filter (fun j:ℕ=>(j:ℝ)≤((n:ℝ)*t)/2),primitiveBinomialMass n t j≤
      Real.exp (-(n:ℝ)*t/12) := by
  let S:Finset ℕ:=(Finset.range (n+1)).filter (fun j:ℕ=>(j:ℝ)≤((n:ℝ)*t)/2)
  let μ:ℝ:=(n:ℝ)*t
  let z:ℝ:=1/2
  have hμ:0≤μ:=by unfold μ; positivity
  have hz:0<z:=by norm_num [z]
  have hlog:-(5/6:ℝ)≤Real.log z:=by
    have he:Real.log (2:ℝ)=Real.log (4/3)+Real.log (3/2):=by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h₁:=Real.log_le_sub_one_of_pos (show 0<(4/3:ℝ) by norm_num)
    have h₂:=Real.log_le_sub_one_of_pos (show 0<(3/2:ℝ) by norm_num)
    unfold z
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub,he]
    linarith
  have hlogneg:Real.log z≤0:=Real.log_nonpos hz.le (by norm_num [z])
  have hmark:Real.exp (μ/2*Real.log z)*(∑ j∈S,primitiveBinomialMass n t j)≤
      ∑ j∈Finset.range (n+1),primitiveBinomialMass n t j*z^j:=by
    rw [Finset.mul_sum]
    have hsub:S⊆Finset.range (n+1):=Finset.filter_subset _ _
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>mul_nonneg (primitiveBinomialMass_nonneg n t ht ht1 _) (pow_nonneg hz.le _)))
    apply Finset.sum_le_sum
    intro j hj
    have he:(j:ℝ)≤μ/2:=(Finset.mem_filter.mp hj).2
    have he':Real.exp (μ/2*Real.log z)≤z^j:=by
      rw [← Real.exp_log (pow_pos hz j),Real.log_pow]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right he hlogneg)
    calc
      _ ≤ z^j*primitiveBinomialMass n t j:=mul_le_mul_of_nonneg_right he' (primitiveBinomialMass_nonneg n t ht ht1 j)
      _ = _:=mul_comm _ _
  have hb:=hmark.trans (primitiveBinomial_mgf_bound n t z ht ht1 hz)
  change Real.exp (μ/2*Real.log z)*(∑ j∈S,primitiveBinomialMass n t j)≤Real.exp (μ*(z-1)) at hb
  have hdiv:∑ j∈S,primitiveBinomialMass n t j≤Real.exp (μ*(z-1))/Real.exp (μ/2*Real.log z):=
    (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using hb)
  rw [← Real.exp_sub] at hdiv
  apply hdiv.trans
  apply Real.exp_le_exp.mpr
  have he:=mul_le_mul_of_nonneg_left hlog hμ
  norm_num [z] at he ⊢
  linarith

end YangEvenCuts
