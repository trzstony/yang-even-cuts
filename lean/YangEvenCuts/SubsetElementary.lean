import YangEvenCuts.InverseBernoulli
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace YangEvenCuts
open scoped BigOperators
open Polynomial
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

noncomputable def subsetElem (s:Finset ι) (t:ι→ℝ) (j:ℕ):ℝ:=
  ∑ I∈s.powersetCard j,∏ i∈I,t i

noncomputable def subsetElemPoly (s:Finset ι) (t:ι→ℝ):ℝ[X]:=
  ∏ i∈s,(1+C (t i)*X)

theorem subsetElem_poly (s:Finset ι) (t:ι→ℝ) (j:ℕ):
    (subsetElemPoly s t).coeff j=subsetElem s t j:=by
  unfold subsetElemPoly subsetElem
  rw [Finset.prod_one_add,finsetSum_coeff,Finset.powersetCard_eq_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.prod_mul_distrib,←map_prod C,Finset.prod_const,coeff_C_mul_X_pow]
  by_cases h:j=I.card
  · simp [h]
  · simp [h,Ne.symm h]

theorem subsetElem_nonneg (s:Finset ι) (t:ι→ℝ) (ht:∀ i∈s,0≤t i) (j:ℕ):0≤subsetElem s t j:=by
  exact Finset.sum_nonneg (fun I hI=>Finset.prod_nonneg (fun i hi=>ht i ((Finset.mem_powersetCard.mp hI).1 hi)))

noncomputable def subsetAverage (t:ι→ℝ) (i h:ι) (k:ι):ℝ:=
  if k=i ∨ k=h then (t i+t h)/2 else t k

theorem subsetElemAverage_poly (s:Finset ι) (t:ι→ℝ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h):
    subsetElemPoly s (subsetAverage t i h)-subsetElemPoly s t=
      C ((t i-t h)^2/4)*X^2*subsetElemPoly ((s.erase i).erase h) t:=by
  let R:=(s.erase i).erase h
  have hh':h∈s.erase i:=Finset.mem_erase.mpr ⟨Ne.symm hne,hh⟩
  have hiR:i∉R:=fun he=>Finset.notMem_erase i s (Finset.mem_of_mem_erase he)
  have hhR:h∉R:=Finset.notMem_erase _ _
  have he:s=insert i (insert h R):=by rw [show insert h R=s.erase i from Finset.insert_erase hh',Finset.insert_erase hi]
  have hnot:i∉insert h R:=by simp [hne,hiR]
  have hprod:subsetElemPoly R (subsetAverage t i h)=subsetElemPoly R t:=by
    unfold subsetElemPoly
    apply Finset.prod_congr rfl
    intro k hk
    rw [subsetAverage,ite_eq_right (by intro H; rcases H with rfl|rfl <;> contradiction)]
  have hpoly (f:ι→ℝ):subsetElemPoly s f=(1+C (f i)*X)*(1+C (f h)*X)*subsetElemPoly R f:=by
    conv_lhs=>rw [he]
    unfold subsetElemPoly
    rw [Finset.prod_insert hnot,Finset.prod_insert hhR]
    ring
  rw [hpoly,hpoly,hprod]
  simp only [subsetAverage,or_true,true_or,ite_eq_left rfl]
  rw [show (t i-t h)^2/4=((t i+t h)/2)^2-t i*t h by ring]
  let m:ℝ:=(t i+t h)/2
  have hm:C m+C m=C (t i)+C (t h):=by rw [←map_add,←map_add]; congr 1; unfold m; ring
  change (1+C m*X)*(1+C m*X)*subsetElemPoly R t-(1+C (t i)*X)*(1+C (t h)*X)*subsetElemPoly R t=C (m^2-t i*t h)*X^2*subsetElemPoly R t
  simp only [map_sub,map_mul,map_pow]
  linear_combination hm*X*subsetElemPoly R t

theorem subsetElemAverage (s:Finset ι) (t:ι→ℝ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h) (j:ℕ):
    subsetElem s (subsetAverage t i h) j-subsetElem s t j=
      if 2≤j then (t i-t h)^2/4*subsetElem ((s.erase i).erase h) t (j-2) else 0:=by
  have H:=congrArg (fun p:ℝ[X]=>p.coeff j) (subsetElemAverage_poly s t i h hi hh hne)
  rw [coeff_sub,subsetElem_poly,subsetElem_poly,mul_assoc,coeff_C_mul,coeff_X_pow_mul'] at H
  rw [H]
  split_ifs with he
  · rw [subsetElem_poly]
  · simp

theorem subsetElem_const (s:Finset ι) (a:ℝ) (j:ℕ):
    subsetElem s (fun _=>a) j=(s.card.choose j:ℝ)*a^j:=by
  unfold subsetElem
  have he:(∑ I∈s.powersetCard j,∏ i∈I,a)=(∑ I∈s.powersetCard j,a^j):=by
    apply Finset.sum_congr rfl
    intro I hI
    rw [Finset.prod_const,(Finset.mem_powersetCard.mp hI).2]
  rw [he,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]

end YangEvenCuts
