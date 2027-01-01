import YangEvenCuts.TransportCostPower
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination
namespace YangEvenCuts
open scoped BigOperators
open NormedSpace

theorem transportCost_series {S:Set (ℝ × ℝ)} (f:ℕ→ℝ × ℝ→ℂ) (g:ℝ × ℝ→ℂ)
    (M:ℕ→ℝ) (A:ℝ) (hM:HasSum M A)
    (hf:∀ k,TransportFourierCost S (f k) (M k))
    (hval:∀ p∈S,HasSum (fun k=>f k p) (g p)):
    TransportFourierCost S g A:=by
  have hnon:∀ k,0≤M k:=fun k=>(hf k).1
  refine ⟨hM.tsum_eq ▸ tsum_nonneg hnon,?_⟩
  intro ι _ C v hv ρ hρ hc
  have hs (i:ι):HasSum (fun k=>C i*f k (v i)) (C i*g (v i)):=(hval _ (hv i)).mul_left _
  have hh:HasSum (fun k=>transportFunctional C v (f k)) (transportFunctional C v g):=by
    unfold transportFunctional
    exact hasSum_sum (s:=Finset.univ) (fun i _=>hs i)
  have hb:∀ k,‖transportFunctional C v (f k)‖≤ρ*M k:=fun k=>(hf k).2 ι C v hv ρ hρ hc
  have hsn:Summable (fun k=>‖transportFunctional C v (f k)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hb (hM.summable.mul_left ρ)
  rw [←hh.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_mono (hM.summable.mul_left ρ) hb).trans_eq (hM.mul_left ρ).tsum_eq)

noncomputable def transportExpTail (k:ℕ) (x:ℂ):ℂ:=∑' n:ℕ,(-x)^n/((n+k).factorial:ℂ)

theorem transportExpTail_hasSum (k:ℕ) (x:ℂ):
    HasSum (fun n:ℕ=>(-x)^n/((n+k).factorial:ℂ)) (transportExpTail k x):=by
  unfold transportExpTail
  apply Summable.hasSum
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ (expSeries_div_summable ‖x‖)
  · intro n
    rw [norm_div,norm_pow,norm_neg,Complex.norm_natCast]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega:n≤n+k)

theorem transportCost_expTail {S:Set (ℝ × ℝ)} {f:ℝ × ℝ→ℂ} {M:ℝ}
    (hf:TransportFourierCost S f M) (k:ℕ):
    TransportFourierCost S (fun p=>transportExpTail k (f p)) (Real.exp M):=by
  have hsum:Summable (fun n:ℕ=>M^n/((n+k).factorial:ℝ)):=by
    refine Summable.of_nonneg_of_le (fun _=>by positivity [hf.1]) ?_ (expSeries_div_summable M)
    · intro n
      apply div_le_div_of_nonneg_left (by positivity [hf.1]) (by positivity)
      exact_mod_cast Nat.factorial_le (by omega:n≤n+k)
  refine transportCost_mono (transportCost_series (fun n p=>(-f p)^n/((n+k).factorial:ℂ)) _ _ _ hsum.hasSum ?_ ?_) ?_
  · intro n
    have hn:=transportCost_scale (transportCost_pow hf n) ((-1:ℂ)^n/((n+k).factorial:ℂ))
    have heq:‖(-1:ℂ)^n/((n+k).factorial:ℂ)‖*M^n=M^n/((n+k).factorial:ℝ):=by
      rw [norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]
      ring
    rw [heq] at hn
    apply transportCost_congr hn
    intro p _
    rw [neg_eq_neg_one_mul,mul_pow]
    ring
  · intro p _
    exact transportExpTail_hasSum k (f p)
  · have hs:=expSeries_div_hasSum_exp M
    have hh:=hsum.tsum_mono hs.summable (fun n=>by
      apply div_le_div_of_nonneg_left (by positivity [hf.1]) (by positivity)
      exact_mod_cast Nat.factorial_le (by omega:n≤n+k))
    rw [hs.tsum_eq] at hh
    simpa [Real.exp_eq_exp_ℝ] using hh

theorem transportExpTail_one (x:ℂ):(-x)*transportExpTail 1 x=Complex.exp (-x)-1:=by
  have hs:=expSeries_div_hasSum_exp (-x)
  have h:HasSum (fun n:ℕ=> (-x)*((-x)^n/((n+1).factorial:ℂ))) ((-x)*transportExpTail 1 x):=
    (transportExpTail_hasSum 1 x).mul_left _
  have hf: (fun n:ℕ=> (-x)*((-x)^n/((n+1).factorial:ℂ)))=(fun n:ℕ=> (-x)^(n+1)/((n+1).factorial:ℂ)):=by
    funext n
    rw [pow_succ']
    ring
  rw [hf] at h
  have hh:=hs.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at hh
  rw [h.tsum_eq,hs.tsum_eq,←Complex.exp_eq_exp_ℂ] at hh
  exact eq_sub_of_add_eq' hh

theorem transportExpTail_two (x:ℂ):x^2*transportExpTail 2 x=Complex.exp (-x)-1+x:=by
  have hs:=expSeries_div_hasSum_exp (-x)
  have h:HasSum (fun n:ℕ=>x^2*((-x)^n/((n+2).factorial:ℂ))) (x^2*transportExpTail 2 x):=
    (transportExpTail_hasSum 2 x).mul_left _
  have hf:(fun n:ℕ=>x^2*((-x)^n/((n+2).factorial:ℂ)))=(fun n:ℕ=> (-x)^(n+2)/((n+2).factorial:ℂ)):=by
    funext n
    rw [pow_add,neg_sq]
    ring
  rw [hf] at h
  have hh:=hs.summable.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,zero_add] at hh
  rw [h.tsum_eq,hs.tsum_eq,←Complex.exp_eq_exp_ℂ] at hh
  linear_combination hh
end YangEvenCuts
