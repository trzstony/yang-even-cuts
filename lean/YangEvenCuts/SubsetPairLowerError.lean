import YangEvenCuts.SubsetPairLower
import YangEvenCuts.SubsetRemainingMean
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subsetPaired_norm_sum (x:PlaneFock n) (j:ℕ)
    (h:∀ S:Finset (Fin (2*n)),(∀ I:Finset (Fin n),I.card=j→pairCoords I≠S)→x S=0):
    ‖x‖^2=∑ I∈(Finset.univ:Finset (Fin n)).powersetCard j,‖x (pairCoords I)‖^2:=by
  let L:=(Finset.univ:Finset (Fin n)).powersetCard j
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _=∑ S∈L.image pairCoords,‖x S‖^2:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro S hS hn
      rw [h S (fun I hi he=>hn (Finset.mem_image.mpr ⟨I,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hi⟩,he⟩)),norm_zero,zero_pow (by decide)]
    _=_:=by
      rw [Finset.sum_image]
      intro i hi k hk h
      exact pairCoords_injective n h

theorem subsetPairLower_error_coeff (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (I:Finset (Fin n)) (hI:I.card=j)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1)) (hsum:∑ i,t i=1):
    let E:=subsetElem Finset.univ t j
    let F:=subsetElem Finset.univ t (j+1)
    let d:=((j+1:ℕ):ℝ)*Real.sqrt (F/E)
    let μ:=∑ i:Fin n,t i*subsetInclusion Finset.univ t j {i}
    (twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1))-
      (d:ℂ) • subsetQ t j) (pairCoords I)=
      ((Real.sqrt F:ℂ)⁻¹)*(∏ i∈I,(Real.sqrt (t i):ℂ))*((μ-(∑ i∈I,t i):ℝ):ℂ):=by
  let E:=subsetElem Finset.univ t j
  let F:=subsetElem Finset.univ t (j+1)
  let d:=((j+1:ℕ):ℝ)*Real.sqrt (F/E)
  let μ:=∑ i:Fin n,t i*subsetInclusion Finset.univ t j {i}
  have hE:0<Real.sqrt E:=Real.sqrt_pos.2 he
  have hF:0<Real.sqrt F:=Real.sqrt_pos.2 he'
  have hμ:=subset_remaining_mean Finset.univ t j hsum he
  change 1-μ=((j+1:ℕ):ℝ)*F/E at hμ
  have hd:d/Real.sqrt E=(1-μ)/Real.sqrt F:=by
    rw [hμ]
    unfold d
    rw [Real.sqrt_div he'.le]
    change ((j+1:ℕ):ℝ)*(Real.sqrt F/Real.sqrt E)/Real.sqrt E=((j+1:ℕ):ℝ)*F/E/Real.sqrt F
    have H1:(Real.sqrt E)^2=E:=Real.sq_sqrt he.le
    have H2:(Real.sqrt F)^2=F:=Real.sq_sqrt he'.le
    have hN:E≠0:=he.ne'
    field_simp [hE.ne',hF.ne',hN]
    rw [H1,H2]
    ring
  have htcomp:∑ i∈Iᶜ,(t i:ℂ)=((1-∑ i∈I,t i:ℝ):ℂ):=by
    have H:=Finset.sum_add_sum_compl I t
    rw [hsum] at H
    push_cast
    exact_mod_cast (show ∑ i∈Iᶜ,t i=1-∑ i∈I,t i by linarith)
  change _= ((Real.sqrt F:ℂ)⁻¹)*_ *_
  rw [PiLp.sub_apply,PiLp.smul_apply,subsetPairLower_Q_at t ht j I hI he',subsetQ_coeff t ht j he I hI,htcomp]
  have hdC: (d:ℂ)*(Real.sqrt E:ℂ)⁻¹=((1-μ:ℝ):ℂ)*(Real.sqrt F:ℂ)⁻¹:=by
    rw [←div_eq_mul_inv,←div_eq_mul_inv]
    exact_mod_cast hd
  change (Real.sqrt F:ℂ)⁻¹*(∏ i∈I,(Real.sqrt (t i):ℂ))*((1-∑ i∈I,t i:ℝ):ℂ)-
    (d:ℂ)*((Real.sqrt E:ℂ)⁻¹*(∏ i∈I,(Real.sqrt (t i):ℂ)))=_
  rw [show (d:ℂ)*((Real.sqrt E:ℂ)⁻¹*(∏ i∈I,(Real.sqrt (t i):ℂ)))=
    (d:ℂ)*(Real.sqrt E:ℂ)⁻¹*(∏ i∈I,(Real.sqrt (t i):ℂ)) by ring] <;> try rw [hdC]
  unfold μ
  push_cast
  ring

theorem subsetPairLower_error (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1)) (hsum:∑ i,t i=1):
    let E:=subsetElem Finset.univ t j
    let F:=subsetElem Finset.univ t (j+1)
    let d:=((j+1:ℕ):ℝ)*Real.sqrt (F/E)
    ‖twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1))-
      (d:ℂ) • subsetQ t j‖^2= E/F*subsetLinearVariance Finset.univ t t j:=by
  let E:=subsetElem Finset.univ t j
  let F:=subsetElem Finset.univ t (j+1)
  let d:=((j+1:ℕ):ℝ)*Real.sqrt (F/E)
  let μ:=∑ i:Fin n,t i*subsetInclusion Finset.univ t j {i}
  let y:=twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1))-(d:ℂ) • subsetQ t j
  have hY (S:Finset (Fin (2*n))) (h:∀ I:Finset (Fin n),I.card=j→pairCoords I≠S):y S=0:=by
    by_cases hh:S.card=2*j
    · have hnon:∀ I:Finset (Fin n),pairCoords I≠S:=by
        intro I hI
        have hc:=congrArg Finset.card hI
        rw [pairCoords_card,hh] at hc
        exact h I (by omega) hI
      change (twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1))-(d:ℂ) • subsetQ t j) S=0
      rw [PiLp.sub_apply,PiLp.smul_apply,subsetPairLower_Q_nonpaired _ _ _ hnon,subsetQ_nonpaired _ _ _ hnon,smul_zero,sub_zero]
    · change (twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1))-(d:ℂ) • subsetQ t j) S=0
      rw [PiLp.sub_apply,PiLp.smul_apply,subsetPairLower_Q_grade _ _ _ hh,subsetQ_grade _ _ _ hh,smul_zero,sub_zero]
  change ‖y‖^2=E/F*subsetLinearVariance Finset.univ t t j
  rw [subsetPaired_norm_sum y j hY]
  unfold subsetLinearVariance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hi: I.card=j:=(Finset.mem_powersetCard.mp hI).2
  change ‖(twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1))-(d:ℂ) • subsetQ t j) (pairCoords I)‖^2=_
  rw [subsetPairLower_error_coeff t ht j I hi he he' hsum]
  have Hsample:subsetLinearSample Finset.univ t I=∑ i∈I,t i:=by unfold subsetLinearSample; rw [←Finset.sum_filter]; simp
  rw [Hsample,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    norm_prod,mul_pow,mul_pow,inv_pow,Real.sq_sqrt he'.le,←Finset.prod_pow]
  have Hprod:(∏ i∈I,‖(Real.sqrt (t i):ℂ)‖^2)=∏ i∈I,t i:=by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (ht i)]
  rw [Hprod,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold subsetLaw
  change F⁻¹*(∏ i∈I,t i)*(μ-(∑ i∈I,t i))^2=E/F*((∏ i∈I,t i)/E*((∑ i∈I,t i)-μ)^2)
  field_simp [show E≠0 from he.ne',show F≠0 from he'.ne']
  <;> ring

end YangEvenCuts
