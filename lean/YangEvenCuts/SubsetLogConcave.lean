import YangEvenCuts.SubsetSmallDegree
namespace YangEvenCuts
open scoped BigOperators
open Polynomial
set_option maxHeartbeats 500000
variable {ι:Type*} [DecidableEq ι]

noncomputable def subsetElemZ (s:Finset ι) (t:ι→ℝ) (k:ℤ):ℝ:=
  if 0≤k then subsetElem s t k.toNat else 0

theorem subsetElemZ_nonneg (s:Finset ι) (t:ι→ℝ) (ht:∀ i∈s,0≤t i) (k:ℤ):0 ≤ subsetElemZ s t k:=by
  unfold subsetElemZ
  split_ifs
  · exact subsetElem_nonneg s t ht _
  · exact le_rfl

theorem subsetElem_insert (s:Finset ι) (t:ι→ℝ) (i:ι) (hi:i∉s) (j:ℕ):
    subsetElem (insert i s) t j=subsetElem s t j+(if 1≤j then t i*subsetElem s t (j-1) else 0):=by
  have hp:subsetElemPoly (insert i s) t=(1+C (t i)*X)*subsetElemPoly s t:=by unfold subsetElemPoly; rw [Finset.prod_insert hi]
  rw [←subsetElem_poly (insert i s) t j,hp,add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul,←pow_one X,coeff_X_pow_mul',subsetElem_poly]
  split_ifs
  · rw [subsetElem_poly]
  · simp

theorem subsetElemZ_insert (s:Finset ι) (t:ι→ℝ) (i:ι) (hi:i∉s) (k:ℤ):
    subsetElemZ (insert i s) t k=subsetElemZ s t k+t i*subsetElemZ s t (k-1):=by
  by_cases h:k<0
  · have h1:k-1<0:=by omega
    rw [subsetElemZ,ite_eq_right (by omega:¬0≤k),subsetElemZ,ite_eq_right (by omega:¬0≤k),subsetElemZ,ite_eq_right (by omega:¬0≤k-1)]
    ring
  · have h0:0≤k:=by omega
    by_cases hZ:k=0
    · subst k
      simp [subsetElemZ,subsetElem_zero]
    · have h1:0≤k-1:=by omega
      rw [subsetElemZ,ite_eq_left h0,subsetElemZ,ite_eq_left h0,subsetElemZ,ite_eq_left h1,subsetElem_insert s t i hi]
      rw [ite_eq_left (by omega:1≤k.toNat),show (k-1).toNat=k.toNat-1 by omega]

/-- Strong adjacent cross-product property; no division by possibly zero coefficients. -/
def subsetStrongLC (a:ℤ→ℝ):Prop:=∀ i j:ℤ,i≤j→a (i-1)*a (j+1)≤a i*a j

theorem subsetStrongLC_adjoin (a:ℤ→ℝ) (ha:subsetStrongLC a) (t:ℝ) (ht:0≤t):
    subsetStrongLC (fun i=>a i+t*a (i-1)):=by
  intro i j hij
  have h0:=ha i j hij
  have h2:=ha (i-1) (j-1) (by omega)
  have hcross: a (i-2)*a (j+1)≤a i*a (j-1):=by
    have H:=ha (i-1) j (by omega)
    change a (i-1-1)*a (j+1)≤_ at H
    rw [show i-1-1=i-2 by ring] at H
    apply H.trans
    by_cases he:i=j
    · subst j; rw [mul_comm]
    · have hh:=ha i (j-1) (by omega)
      rw [show j-1+1=j by ring] at hh
      exact hh
  have h2':a (i-2)*a j≤a (i-1)*a (j-1):=by simpa only [show i-1-1=i-2 by ring,show j-1+1=j by ring] using h2
  have h1:=mul_le_mul_of_nonneg_left hcross ht
  have h3:=mul_le_mul_of_nonneg_left h2' (sq_nonneg t)
  simp only [show i-1-1=i-2 by ring,show j+1-1=j by ring]
  nlinarith only [h0,h1,h3]

theorem subsetElemZ_empty (t:ι→ℝ):
    subsetStrongLC (subsetElemZ (∅:Finset ι) t):=by
  have he (k:ℤ):subsetElemZ (∅:Finset ι) t k=if k=0 then 1 else 0:=by
    unfold subsetElemZ subsetElem
    by_cases h:0≤k
    · rw [ite_eq_left h]
      by_cases h0:k=0
      · subst k; simp
      · have hh:k.toNat≠0:=by omega
        rw [ite_eq_right h0,Finset.powersetCard_eq_empty.mpr (by simp; omega),Finset.sum_empty]
    · rw [ite_eq_right h,ite_eq_right (by omega)]
  intro i j hij
  rw [he,he,he,he]
  split_ifs <;> norm_num at * <;> omega

theorem subsetElemZ_strongLC (s:Finset ι) (t:ι→ℝ) (ht:∀ i∈s,0≤t i):
    subsetStrongLC (subsetElemZ s t):=by
  induction s using Finset.induction_on with
  | empty => exact subsetElemZ_empty t
  | insert i s hi ih =>
    have ht':∀ k∈s,0≤t k:=fun k hk=>ht k (Finset.mem_insert_of_mem hk)
    have H:=subsetStrongLC_adjoin (subsetElemZ s t) (ih ht') (t i) (ht i (Finset.mem_insert_self _ _))
    have h:subsetElemZ (insert i s) t=(fun k=>subsetElemZ s t k+t i*subsetElemZ s t (k-1)):=funext (subsetElemZ_insert s t i hi)
    rwa [h]

end YangEvenCuts
