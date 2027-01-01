import YangEvenCuts.SubsetComplexPairLower
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subsetComplexPairLower_norm (t:Fin n→ℝ) (z:Fin n→ℂ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1))
    (hz:∑ i,star (z i)*(Real.sqrt (t i):ℂ)=0):
    let a:=fun i=>star (z i)*(Real.sqrt (t i):ℂ)
    ‖twoFormLower (subsetComplexPairForm z) (subsetQ t (j+1))‖^2=
      subsetElem Finset.univ t j/subsetElem Finset.univ t (j+1)*
        ∑ I∈(Finset.univ:Finset (Fin n)).powersetCard j,subsetLaw Finset.univ t j I*‖∑ i∈I,a i‖^2:=by
  let a:=fun i:Fin n=>star (z i)*(Real.sqrt (t i):ℂ)
  let E:=subsetElem Finset.univ t j
  let F:=subsetElem Finset.univ t (j+1)
  let y:=twoFormLower (subsetComplexPairForm z) (subsetQ t (j+1))
  change ‖y‖^2=E/F*∑ I∈(Finset.univ:Finset (Fin n)).powersetCard j,subsetLaw Finset.univ t j I*‖∑ i∈I,a i‖^2
  have hY (S:Finset (Fin (2*n))) (h:∀ I:Finset (Fin n),I.card=j→pairCoords I≠S):y S=0:=by
    by_cases hh:S.card=2*j
    · have hnon:∀ I:Finset (Fin n),pairCoords I≠S:=by
        intro I hI
        have hc:=congrArg Finset.card hI
        rw [pairCoords_card,hh] at hc
        exact h I (by omega) hI
      exact subsetComplexPairLower_Q_nonpaired _ _ _ _ hnon
    · exact subsetComplexPairLower_Q_grade _ _ _ _ hh
  rw [subsetPaired_norm_sum y j hY,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hi:I.card=j:=(Finset.mem_powersetCard.mp hI).2
  have hc:∑ i∈Iᶜ,a i= -(∑ i∈I,a i):=by
    have H:=Finset.sum_add_sum_compl I a
    change ∑ i,a i=0 at hz
    rw [hz] at H
    linear_combination H
  change ‖twoFormLower (subsetComplexPairForm z) (subsetQ t (j+1)) (pairCoords I)‖^2=_
  rw [subsetComplexPairLower_Q_at t z ht j I hi he']
  change ‖((Real.sqrt F:ℂ)⁻¹)*(∏ i∈I,(Real.sqrt (t i):ℂ))*(∑ i∈Iᶜ,a i)‖^2=_
  rw [hc,norm_mul,norm_neg,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),norm_prod,mul_pow,mul_pow,inv_pow,Real.sq_sqrt he'.le,←Finset.prod_pow]
  have Hprod:(∏ i∈I,‖(Real.sqrt (t i):ℂ)‖^2)=∏ i∈I,t i:=by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (ht i)]
  rw [Hprod]
  unfold subsetLaw
  change F⁻¹*(∏ i∈I,t i)*‖∑ i∈I,a i‖^2=E/F*((∏ i∈I,t i)/E*‖∑ i∈I,a i‖^2)
  field_simp [show E≠0 from he.ne',show F≠0 from he'.ne']

theorem subsetComplexSecond_bound (t:Fin n→ℝ) (a:Fin n→ℂ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j):
    let μ:=∑ i:Fin n,(subsetInclusion Finset.univ t j {i}:ℂ)*a i
    ∑ I∈(Finset.univ:Finset (Fin n)).powersetCard j,subsetLaw Finset.univ t j I*‖∑ i∈I,a i‖^2
      ≤2*subsetComplexVariance Finset.univ t a j+2*‖μ‖^2:=by
  let μ:=∑ i:Fin n,(subsetInclusion Finset.univ t j {i}:ℂ)*a i
  change _≤2*subsetComplexVariance Finset.univ t a j+2*‖μ‖^2
  unfold subsetComplexVariance
  change _≤2*(∑ I∈(Finset.univ:Finset (Fin n)).powersetCard j,subsetLaw Finset.univ t j I*
    ‖(∑ i:Fin n,if i∈I then a i else 0)-μ‖^2)+2*‖μ‖^2
  rw [Finset.mul_sum,←mul_one (2*‖μ‖^2),←subsetLaw_sum Finset.univ t j he,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro I hI
  have hL:0≤subsetLaw Finset.univ t j I:=div_nonneg (Finset.prod_nonneg fun i _=>ht i) he.le
  have heq:(∑ i:Fin n,if i∈I then a i else 0)=∑ i∈I,a i:=by rw [←Finset.sum_filter]; simp
  rw [heq]
  let x:=∑ i∈I,a i
  have htri:‖x‖≤‖x-μ‖+‖μ‖:=by simpa using norm_add_le (x-μ) μ
  have hs:=pow_le_pow_left₀ (norm_nonneg x) htri 2
  have hsq:‖x‖^2≤2*‖x-μ‖^2+2*‖μ‖^2:=by nlinarith [sq_nonneg (‖x-μ‖-‖μ‖)]
  change subsetLaw Finset.univ t j I*‖x‖^2≤_
  nlinarith only [mul_le_mul_of_nonneg_left hsq hL]

end YangEvenCuts
