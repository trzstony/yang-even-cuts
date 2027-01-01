import YangEvenCuts.SubsetCentralWindow
import YangEvenCuts.SubsetOrthogonalSplit
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 750000
variable {n:ℕ}

theorem subsetCentral_e_relative (r j:ℕ) (hn:4≤n) (hj:j≤n) (hjr:j≤2*r)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1) (κ:ℝ)
    (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ):
    0≤1-subsetElem Finset.univ t j/subsetFlat n j ∧
      1-subsetElem Finset.univ t j/subsetFlat n j≤8*Real.exp 2*κ:=by
  have H:=subsetElem_relative (Finset.univ:Finset (Fin n)) (by simpa using hn) t (fun i _=>ht i) hsum j (by simpa using hj)
  simp only [Finset.card_univ,Fintype.card_fin] at H
  change _ ∧ 1-subsetElem Finset.univ t j/subsetFlat n j≤_ at H
  refine ⟨H.1,H.2.trans ?_⟩
  have hh:(j:ℝ)≤2*(r:ℝ):=by exact_mod_cast hjr
  have hs:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) hh 2
  have hD:0≤subsetDeviation Finset.univ (1/(n:ℝ)) t:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have H1:=mul_le_mul_of_nonneg_right hs hD
  have H2:=mul_le_mul_of_nonneg_left hd (show 0≤4 by norm_num)
  have H3:(j:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤4*κ:=by nlinarith only [H1,H2]
  nlinarith only [mul_le_mul_of_nonneg_left H3 (show 0≤2*Real.exp 2 by positivity)]

theorem subsetCentral_e_half (r j:ℕ) (hr:0<r) (hn:4≤n) (hj:j≤n) (hjr:j≤2*r)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1) (κ:ℝ)
    (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ) (hκ:8*Real.exp 2*κ≤1/2):
    subsetFlat n j/2≤subsetElem Finset.univ t j ∧ 0<subsetElem Finset.univ t j:=by
  have hh:=subsetCentral_e_relative r j hn hj hjr t ht hsum κ hd
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hf:0<subsetFlat n j:=by
    unfold subsetFlat
    have hc:0<(n.choose j:ℝ):=by exact_mod_cast Nat.choose_pos hj
    positivity
  have H:1/2≤subsetElem Finset.univ t j/subsetFlat n j:=by linarith [hh.2]
  have H2:subsetFlat n j/2≤subsetElem Finset.univ t j:=by
    have H3:=(le_div_iff₀ hf).mp H
    linarith
  exact ⟨H2,lt_of_lt_of_le (by positivity) H2⟩

theorem subsetCentral_max_weight (r:ℕ) (hr:0<r) (hn:3*r≤n) (t:Fin n→ℝ) (κ:ℝ) (hκ:0≤κ)
    (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ):
    ∀ i:Fin n,t i≤(1+Real.sqrt κ)/(r:ℝ):=by
  intro i
  let D:=subsetDeviation Finset.univ (1/(n:ℝ)) t
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hD:0≤D:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hS:Real.sqrt D≤Real.sqrt κ/(r:ℝ):=by
    apply (le_div_iff₀ hr0).mpr
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,Real.sq_sqrt hD,Real.sq_sqrt hκ]
    nlinarith only [hd]
  have hN:1/(n:ℝ)≤1/(r:ℝ):=div_le_div_of_nonneg_left zero_le_one hr0 (by exact_mod_cast (show r≤n by omega))
  have hi:=subsetDeviation_point t i
  change |t i-1/(n:ℝ)|≤Real.sqrt D at hi
  have H: t i-1/(n:ℝ)≤Real.sqrt κ/(r:ℝ):=(le_abs_self _).trans (hi.trans hS)
  rw [add_div]
  linarith

theorem subsetCentral_perp_const (r j:ℕ) (hr:0<r) (hjr:j+1≤2*r)
    (t:Fin n→ℝ) (κ:ℝ) (hκ:0≤κ) (hκ1:κ≤1)
    (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ):
    24*((j:ℝ)+1)*((1+Real.sqrt κ)/(r:ℝ))*
      (2+(2*Real.exp 3*(j:ℝ))^2*subsetDeviation Finset.univ (1/(n:ℝ)) t)+2
      ≤96*(2+16*(Real.exp 3)^2)+2:=by
  let D:=subsetDeviation Finset.univ (1/(n:ℝ)) t
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have hjr':(j:ℝ)+1≤2*(r:ℝ):=by exact_mod_cast hjr
  have hD:0≤D:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hS:Real.sqrt κ≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    rw [Real.sq_sqrt hκ,one_pow]
    exact hκ1
  have hA:((j:ℝ)+1)*((1+Real.sqrt κ)/(r:ℝ))≤4:=by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hr0).mpr
    have H:=mul_le_mul hjr' (show 1+Real.sqrt κ≤2 by linarith) (by positivity) (by positivity :0≤2*(r:ℝ))
    nlinarith only [H]
  have hB:(j:ℝ)^2*D≤4:=by
    have hh:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) (show (j:ℝ)≤2*(r:ℝ) by linarith) 2
    have H:=mul_le_mul_of_nonneg_right hh hD
    nlinarith only [H,hd,hκ1]
  have hB':(2*Real.exp 3*(j:ℝ))^2*D≤16*(Real.exp 3)^2:=by
    have H:=mul_le_mul_of_nonneg_left hB (show 0≤4*(Real.exp 3)^2 by positivity)
    nlinarith only [H]
  change 24*((j:ℝ)+1)*((1+Real.sqrt κ)/(r:ℝ))*(2+(2*Real.exp 3*(j:ℝ))^2*D)+2≤_
  have H1:=mul_le_mul hA (show 2+(2*Real.exp 3*(j:ℝ))^2*D≤2+16*(Real.exp 3)^2 by linarith) (by positivity) (by norm_num:0≤(4:ℝ))
  nlinarith only [H1]

end YangEvenCuts
