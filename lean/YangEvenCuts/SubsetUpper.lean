import YangEvenCuts.SubsetSimplex
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem subsetElem_uniform_max (s:Finset ι) (m:ℝ) (hs:s.Nonempty) (t:ι→ℝ) (ht:t∈subsetSimplex s m) (j:ℕ):
    subsetElem s t j≤(s.card.choose j:ℝ)*(m/(s.card:ℝ))^j:=by
  let a:=m/(s.card:ℝ)
  have hpot:0≤subsetDeviation s a t:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  by_contra! H
  let δ:ℝ:=(subsetElem s t j-(s.card.choose j:ℝ)*a^j)/(2*(subsetDeviation s a t+1))
  have hδ:0<δ:=div_pos (by linarith) (by positivity)
  let F:=fun u:ι→ℝ=>subsetElem s u j-δ*subsetDeviation s a u
  have hF:Continuous F:=(subsetElem_continuous s j).sub (continuous_const.mul (subsetDeviation_continuous s a))
  have hstep:∀ u∈subsetSimplex s m,∀ i h:ι,i∈s→h∈s→u i≠u h→F u<F (subsetAverage u i h):=by
    intro u hu i h hi hh hne
    have hn:i≠h:=fun H=>hne (congrArg u H)
    have H1:=subsetElemAverage s u i h hi hh hn j
    have hE:0≤subsetElem s (subsetAverage u i h) j-subsetElem s u j:=by
      rw [H1]
      split_ifs
      · exact mul_nonneg (by positivity) (subsetElem_nonneg _ _ (fun k hk=>(hu.1 k).1) _)
      · exact le_rfl
    have hP:=subsetAverage_deviation s u i h hi hh hn a
    have hs:0<(u i-u h)^2/2:=div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by norm_num)
    have hpos:=mul_pos hδ hs
    unfold F
    have H:=congrArg (fun x:ℝ=>δ*x) hP
    nlinarith only [hE,H,hpos]
  have hcongr:∀ u v:ι→ℝ,(∀ i∈s,u i=v i)→F u=F v:=by
    intro u v he
    unfold F subsetDeviation
    rw [subsetElem_congr s u v j he]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i hi]
  have hmax:=subset_simplex_uniform_max s m hs t ht F hF hstep hcongr
  have hD:subsetDeviation s a (fun _=>a)=0:=by simp [subsetDeviation]
  change F t≤F (fun _=>a) at hmax
  unfold F at hmax
  rw [subsetElem_const,hD,mul_zero,sub_zero] at hmax
  have hδmul:δ*(2*(subsetDeviation s a t+1))=subsetElem s t j-(s.card.choose j:ℝ)*a^j:=by
    unfold δ
    field_simp
  nlinarith only [hmax,hδmul,hδ,mul_nonneg hδ.le hpot]

theorem subsetElem_uniform_upper (s:Finset ι) (m:ℝ) (hs:s.Nonempty) (hm:0≤m)
    (t:ι→ℝ) (ht:∀ i∈s,0≤t i) (hsum:∑ i∈s,t i=m) (j:ℕ):
    subsetElem s t j≤(s.card.choose j:ℝ)*(m/(s.card:ℝ))^j:=by
  let u:=fun i:ι=>if i∈s then t i else 0
  have hu: u∈subsetSimplex s m:=by
    constructor
    · intro i
      by_cases hi:i∈s
      · have H:t i≤m:=by rw [←hsum]; exact Finset.single_le_sum (fun k hk=>ht k hk) hi
        simpa [u,hi] using And.intro (ht i hi) H
      · simpa [u,hi] using hm
    · have he:(∑ i∈s,u i)=∑ i∈s,t i:=Finset.sum_congr rfl (fun i hi=>by simp [u,hi])
      rw [he,hsum]
  rw [subsetElem_congr s t u j (fun i hi=>by simp [u,hi])]
  exact subsetElem_uniform_max s m hs u hu j

end YangEvenCuts
