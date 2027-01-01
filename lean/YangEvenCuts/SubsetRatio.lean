import YangEvenCuts.SubsetLower
import YangEvenCuts.SubsetSmallDegree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem subset_choose_ratio (n j:ℕ) (hn:4≤n) (hj:2≤j) (hjn:j≤n):
    ((n-2).choose (j-2):ℝ)*(1/((n-2:ℕ):ℝ))^(j-2)≤
      (2*Real.exp 2)*(j:ℝ)^2*((n.choose j:ℝ)*(1/(n:ℝ))^j):=by
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hn4:4≤(n:ℝ):=by exact_mod_cast hn
  have hn1:0<(n:ℝ)-1:=by linarith
  have hn2:0<(n:ℝ)-2:=by linarith
  have hj2:2≤(j:ℝ):=by exact_mod_cast hj
  have htwo (k:ℕ):2*(k.choose 2)=k*(k-1):=by
    have H:=Nat.choose_succ_right_eq k 1
    simpa [Nat.mul_comm] using H
  have H:=Nat.choose_mul (n:=n) (k:=j) (s:=2) hj
  have hchoose:n.choose j*(j*(j-1))=(n*(n-1))*((n-2).choose (j-2)):=by
    rw [←htwo j,←htwo n]
    calc
      _=2*(n.choose j*j.choose 2):=by ring
      _=2*(n.choose 2*(n-2).choose (j-2)):=by rw [H]
      _=_:=by ring
  have Hreal:((n.choose j:ℝ))*((j:ℝ)*((j:ℝ)-1))=(n:ℝ)*((n:ℝ)-1)*(((n-2).choose (j-2):ℝ)):=by
    have H:=congrArg (fun k:ℕ=>(k:ℝ)) hchoose
    push_cast [Nat.cast_sub (show 1≤j by omega),Nat.cast_sub (show 1≤n by omega)] at H
    exact H
  have hchoose':(((n-2).choose (j-2):ℝ))=(n.choose j:ℝ)*((j:ℝ)*((j:ℝ)-1))/((n:ℝ)*((n:ℝ)-1)):=by
    apply (eq_div_iff (by positivity)).2
    linarith only [Hreal,show (((n-2).choose (j-2):ℝ))*((n:ℝ)*((n:ℝ)-1))=(n:ℝ)*((n:ℝ)-1)*(((n-2).choose (j-2):ℝ)) by ring]
  have hcast:((n-2:ℕ):ℝ)=(n:ℝ)-2:=Nat.cast_sub (by omega)
  rw [hcast]
  let e:ℝ:=(n.choose j:ℝ)*(1/(n:ℝ))^j
  have he:0<e:=mul_pos (by exact_mod_cast Nat.choose_pos hjn) (by positivity)
  have heq:((n-2).choose (j-2):ℝ)*(1/((n:ℝ)-2))^(j-2)=
      e*((j:ℝ)*((j:ℝ)-1)*((n:ℝ)/((n:ℝ)-1))*((n:ℝ)/((n:ℝ)-2))^(j-2)):=by
    unfold e
    rw [hchoose',show (1/(n:ℝ))^j=(1/(n:ℝ))^(j-2)*(1/(n:ℝ))^2 by rw [←pow_add,show j-2+2=j by omega]]
    rw [div_pow,div_pow,div_pow,one_pow,one_pow]
    simp only [one_div,←inv_pow]
    field_simp [hn0.ne',hn1.ne',hn2.ne',pow_ne_zero _ hn0.ne',pow_ne_zero _ hn2.ne']
    ring_nf
    have HC:(n:ℝ)^(j-2)*((n:ℝ)⁻¹)^(j-2)=1:=by rw [←mul_pow,mul_inv_cancel₀ hn0.ne',one_pow]
    linear_combination -((n.choose j:ℝ)*((j:ℝ)-1)*((-2+(n:ℝ))⁻¹)^(j-2))*HC
  rw [heq]
  have hrat: (n:ℝ)/((n:ℝ)-1)≤2:=by apply (div_le_iff₀ hn1).2; linarith
  have hpow:((n:ℝ)/((n:ℝ)-2))^(j-2)≤Real.exp 2:=by
    have hlog:=Real.log_le_sub_one_of_pos (div_pos hn0 hn2)
    have hrate:Real.log ((n:ℝ)/((n:ℝ)-2))≤2/((n:ℝ)-2):=by
      rw [show (n:ℝ)/((n:ℝ)-2)-1=2/((n:ℝ)-2) by field_simp; ring] at hlog
      exact hlog
    have hcast2:((j-2:ℕ):ℝ)≤(n:ℝ)-2:=by rw [←hcast]; exact_mod_cast (show j-2≤n-2 by omega)
    rw [←Real.exp_log (div_pos hn0 hn2),←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (j-2))
    have H:=mul_le_mul_of_nonneg_right hcast2 (div_nonneg (by norm_num : 0≤(2:ℝ)) hn2.le)
    rw [show ((n:ℝ)-2)*(2/((n:ℝ)-2))=2 by field_simp] at H
    exact hh.trans H
  have hj1:0≤(j:ℝ)*((j:ℝ)-1):=mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hj2:(j:ℝ)*((j:ℝ)-1)≤(j:ℝ)^2:=by nlinarith [show 0≤(j:ℝ) by positivity]
  have hrat0:0≤(n:ℝ)/((n:ℝ)-1):=by positivity
  have H:=mul_le_mul hj2 hrat hrat0 (sq_nonneg (j:ℝ))
  have H2:=mul_le_mul H hpow (by positivity) (by positivity :0≤(j:ℝ)^2*2)
  have H3:=mul_le_mul_of_nonneg_left H2 he.le
  change _≤2*Real.exp 2*(j:ℝ)^2*e
  linarith only [H3]

theorem subsetElem_relative {ι:Type*} [Fintype ι] [DecidableEq ι] (s:Finset ι) (hs:4≤s.card) (t:ι→ℝ)
    (ht:∀ i∈s,0≤t i) (hsum:∑ i∈s,t i=1) (j:ℕ) (hj:j≤s.card):
    let e:ℝ:=(s.card.choose j:ℝ)*(1/(s.card:ℝ))^j
    0≤1-subsetElem s t j/e ∧
      1-subsetElem s t j/e≤2*Real.exp 2*(j:ℝ)^2*subsetDeviation s (1/(s.card:ℝ)) t:=by
  let e:ℝ:=(s.card.choose j:ℝ)*(1/(s.card:ℝ))^j
  have hcard:0<(s.card:ℝ):=by exact_mod_cast (show 0<s.card by omega)
  have he:0<e:=mul_pos (by exact_mod_cast Nat.choose_pos hj) (by positivity)
  have hupper:subsetElem s t j≤e:=subsetElem_uniform_upper s 1 (Finset.card_pos.mp (by omega)) zero_le_one t ht hsum j
  refine ⟨sub_nonneg.mpr ((div_le_one he).2 hupper),?_⟩
  by_cases h:j≤1
  · interval_cases j
    · simp [subsetElem_zero,e]
    · simp [subsetElem_one,hsum,e,show (s.card:ℝ)≠0 from hcard.ne',subsetDeviation]
      positivity
  · have h2:2≤j:=by omega
    have H:=subsetElem_lower_variance s hs t ht hsum j h2 hj
    have hrat:=subset_choose_ratio s.card j hs h2 hj
    have hD:0≤subsetDeviation s (1/(s.card:ℝ)) t := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have HH:=H.trans (mul_le_mul_of_nonneg_right hrat hD)
    change 1-subsetElem s t j/e≤_
    rw [show 1-subsetElem s t j/e=(e-subsetElem s t j)/e by field_simp]
    apply (div_le_iff₀ he).2
    change e-subsetElem s t j≤_ at HH
    linarith only [HH,show (2*Real.exp 2*(j:ℝ)^2*e)*subsetDeviation s (1/(s.card:ℝ)) t=(2*Real.exp 2*(j:ℝ)^2*subsetDeviation s (1/(s.card:ℝ)) t)*e by ring]

end YangEvenCuts
