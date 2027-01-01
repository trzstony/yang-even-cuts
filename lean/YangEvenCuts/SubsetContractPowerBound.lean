import YangEvenCuts.SubsetPairLowerError
import YangEvenCuts.SubsetCenteredVariance
import YangEvenCuts.SubsetRatio
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem subsetElem_neighbor_ratio (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (hn:0<n) (j:ℕ) (hj:j<n) (hj2:3*j≤2*n)
    (hnext:((n.choose (j+1):ℝ)*(1/(n:ℝ))^(j+1))/2≤subsetElem Finset.univ t (j+1)):
    subsetElem Finset.univ t j/subsetElem Finset.univ t (j+1)≤6*((j:ℝ)+1):=by
  let E:=subsetElem Finset.univ t j
  let F:=subsetElem Finset.univ t (j+1)
  let e:ℝ:=(n.choose j:ℝ)*(1/(n:ℝ))^j
  let f:ℝ:=(n.choose (j+1):ℝ)*(1/(n:ℝ))^(j+1)
  have hn0:0<(n:ℝ):=by exact_mod_cast hn
  have hnj:0<(n:ℝ)-(j:ℝ):=sub_pos.mpr (by exact_mod_cast hj)
  have hf0:0<f:=mul_pos (by exact_mod_cast Nat.choose_pos (by omega:j+1≤n)) (by positivity)
  have hF0:0<F:=lt_of_lt_of_le (by positivity :0<f/2) hnext
  have hE0:0≤E:=subsetElem_nonneg _ _ (fun i _=>ht i) _
  have hE:E≤e:=by
    have H:=subsetElem_uniform_upper (Finset.univ:Finset (Fin n)) 1
      (Finset.card_pos.mp (by simpa using hn)) zero_le_one t (fun i _=>ht i) hsum j
    simpa [e] using H
  have Hchoose:=Nat.choose_succ_right_eq n j
  have HH:=congrArg (fun k:ℕ=>(k:ℝ)) Hchoose
  push_cast [Nat.cast_sub hj.le] at HH
  have hratio:e/f=(n:ℝ)*((j:ℝ)+1)/((n:ℝ)-(j:ℝ)):=by
    apply (div_eq_iff hf0.ne').2
    unfold e f
    rw [pow_succ]
    field_simp
    linarith only [HH]
  have h3: (n:ℝ)/((n:ℝ)-(j:ℝ))≤3:=by
    apply (div_le_iff₀ hnj).2
    have H:3*(j:ℝ)≤2*(n:ℝ):=by exact_mod_cast hj2
    linarith
  have hratio2:e/f≤3*((j:ℝ)+1):=by
    rw [hratio,show (n:ℝ)*((j:ℝ)+1)/((n:ℝ)-(j:ℝ))=(n:ℝ)/((n:ℝ)-(j:ℝ))*((j:ℝ)+1) by ring]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  change E/F≤_
  have HH:=div_le_div_of_nonneg_left hE0 (by positivity : 0<f/2) hnext
  calc
    _≤E/(f/2):=HH
    _≤e/(f/2):=div_le_div_of_nonneg_right hE (by positivity)
    _=2*(e/f):=by ring
    _≤_:=by linarith only [hratio2]

theorem subsetPairLower_error_bound (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (hn:0<n) (j:ℕ) (hj:j<n) (hj2:3*j≤2*n)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1))
    (hnext:((n.choose (j+1):ℝ)*(1/(n:ℝ))^(j+1))/2≤subsetElem Finset.univ t (j+1)):
    let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
    ‖twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1))-(d:ℂ) • subsetQ t j‖^2≤
      12*((j:ℝ)+1)*subsetDeviation Finset.univ (1/(n:ℝ)) t:=by
  dsimp only
  rw [subsetPairLower_error t ht j he he' hsum]
  have hv:=subsetLinearVariance_center_bound Finset.univ t t j (1/(n:ℝ)) he (fun i _=>ht i)
  have hr:=subsetElem_neighbor_ratio t ht hsum hn j hj hj2 hnext
  have hD:0≤subsetDeviation Finset.univ (1/(n:ℝ)) t:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have H1:=mul_le_mul_of_nonneg_left hv (div_nonneg he.le he'.le)
  have H2:=mul_le_mul_of_nonneg_right hr (show 0≤2*subsetDeviation Finset.univ (1/(n:ℝ)) t by positivity)
  exact H1.trans (H2.trans_eq (by unfold subsetDeviation; ring))

end YangEvenCuts
