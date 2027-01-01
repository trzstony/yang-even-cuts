import YangEvenCuts.SubsetGramDeviation
import YangEvenCuts.SubsetReverseDiffuse
import YangEvenCuts.SubsetBestMap
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
set_option maxHeartbeats 600000
variable {n:ℕ}

theorem subsetBest_qualifying_weight (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (r:ℕ) (hr:1≤r) (hn:3*r≤n)
    (hs:∑ i,t i=1) (he:0<subsetElem Finset.univ t r)
    (hsmall:wickHSsq (inverseOneBodyGram (frameExteriorMap e (subsetQ t r))-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)≤(1/24:ℝ)^2):
    t∈subsetBestWeights n r:=by
  have hn0:0<(n:ℝ):=by exact_mod_cast (by omega :0<n)
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  let m:ℝ:=(r:ℝ)/(n:ℝ)
  let π:=fun i:Fin n=>subsetInclusion Finset.univ t r {i}
  have hm:m≤1/3:=by
    apply (div_le_iff₀ hn0).mpr
    have H:(3:ℝ)*r≤n:=by exact_mod_cast hn
    linarith
  have hdev:2*subsetDeviation Finset.univ m π≤(1/24:ℝ)^2:=by
    rw [←subsetGram_deviation e t ht r he m]
    exact hsmall
  have hpi:∀ i:Fin n,π i≤3/8:=by
    intro i
    have H:(π i-m)^2≤subsetDeviation Finset.univ m π:=Finset.single_le_sum (fun k _=>sq_nonneg (π k-m)) (Finset.mem_univ i)
    have H2:π i-m≤1/24:=by nlinarith only [hdev,H,sq_nonneg (π i-m-1/24)]
    linarith
  have hrev:=subsetReverse_deviation (Finset.univ:Finset (Fin n)) t r hr
    (by obtain ⟨i⟩:=Fin.pos_iff_nonempty.mp (show 0<n by omega); exact ⟨i,Finset.mem_univ _⟩)
    (fun i _=>ht i) hs he (fun i _=>hpi i)
  simp only [Finset.card_univ,Fintype.card_fin] at hrev
  change (r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤16*subsetDeviation Finset.univ m π at hrev
  refine ⟨?_,hs⟩
  intro i
  refine ⟨ht i,?_⟩
  have H:(t i-1/(n:ℝ))^2≤subsetDeviation Finset.univ (1/(n:ℝ)) t:=
    Finset.single_le_sum (fun k _=>sq_nonneg (t k-1/(n:ℝ))) (Finset.mem_univ i)
  have H2:((r:ℝ)*(t i-1/(n:ℝ)))^2≤(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t:=by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left H (sq_nonneg _)
  have H3:(r:ℝ)*(t i-1/(n:ℝ))≤1/6:=by
    nlinarith only [hdev,hrev,H2,sq_nonneg ((r:ℝ)*(t i-1/(n:ℝ))-1/6)]
  have heq:(r:ℝ)*(1/(n:ℝ))=m:=by unfold m; ring
  rw [mul_sub,heq] at H3
  apply (le_div_iff₀ (show 0<(2*r:ℝ) by positivity)).2
  nlinarith only [hm,H3]

end YangEvenCuts
