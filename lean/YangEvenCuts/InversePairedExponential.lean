import YangEvenCuts.InverseWeightedPower
import YangEvenCuts.InverseProductTop
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inversePairedExponential (z:Fin n→ℝ):PlaneFock n:=
  ∑ j∈Finset.range (n+1),((j.factorial:ℂ)⁻¹) • gradeEmbed (twoPower (inversePairForm z) j)

theorem inversePairedExponential_coeff (z:Fin n→ℝ) (I:Finset (Fin n)):
    inversePairedExponential z (pairCoords I)=∏ i∈I,(z i:ℂ):=by
  unfold inversePairedExponential
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single I.card]
  · rw [PiLp.smul_apply,inversePairForm_twoPower,gradeEmbed_at,dif_pos (pairCoords_card I)]
    change (↑(I.card.factorial):ℂ)⁻¹ * embedPaired ((I.card.factorial:ℂ) • inversePairedMonomial z I.card) (pairIndex (⟨I,rfl⟩:DetIndex n I.card))=_
    rw [embedPaired_at,Pi.smul_apply,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero I.card),one_mul]
    rfl
  · intro j hj hne
    rw [PiLp.smul_apply,gradeEmbed_support _ _ (by rw [pairCoords_card]; omega),smul_zero]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by have hh:=Finset.card_le_univ I; simp at hh; omega)))

theorem inversePairedExponential_zero (z:Fin n→ℝ) (S:Finset (Fin (2*n))) (hS:∀ I:Finset (Fin n),pairCoords I≠S):
    inversePairedExponential z S=0:=by
  unfold inversePairedExponential
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [PiLp.smul_apply,inversePairForm_twoPower,gradeEmbed_at]
  split_ifs with h
  · have hh:∀ I:DetIndex n j,pairIndex I≠(⟨S,h⟩:DetIndex (2*n) (2*j)):=by
      intro I H
      apply hS I.val
      exact congrArg (fun K:DetIndex (2*n) (2*j)=>K.val) H
    rw [embedPaired_zero _ _ hh,smul_zero]
  · simp

theorem inversePairedCoeff_top (z:Fin n→ℝ) (hz:∀ i,0≤z i) (I:Finset (Fin n)):
    inversePairedCoeff (fun i=>inverseTopProbability (z i)) I=
      (∏ i:Fin n,(Real.sqrt (1+(z i)^2))⁻¹)*(∏ i∈I,z i):=by
  unfold inversePairedCoeff
  simp_rw [(inverseTopProbability_sqrt _ (hz _)).1,(inverseTopProbability_sqrt _ (hz _)).2,div_eq_mul_inv,one_mul]
  rw [Finset.prod_mul_distrib]
  calc
    _=(∏ i∈I,(Real.sqrt (1+(z i)^2))⁻¹)*(∏ i∈Iᶜ,(Real.sqrt (1+(z i)^2))⁻¹)*(∏ i∈I,z i):=by ring
    _=_:=by rw [Finset.prod_mul_prod_compl]

theorem inversePairedExponential_normalized (z:Fin n→ℝ) (hz:∀ i,0≤z i):
    inversePairedProduct (fun i=>inverseTopProbability (z i))=
      ((‖inversePairedExponential z‖:ℂ)⁻¹) • inversePairedExponential z:=by
  let C:=∏ i:Fin n,(Real.sqrt (1+(z i)^2))⁻¹
  have hC:0<C:=Finset.prod_pos (fun i _=>inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have he:inversePairedProduct (fun i=>inverseTopProbability (z i))=(C:ℂ) • inversePairedExponential z:=by
    ext S
    by_cases h:∃ I:Finset (Fin n),pairCoords I=S
    · obtain ⟨I,rfl⟩:=h
      rw [inversePairedProduct_at,PiLp.smul_apply,inversePairedExponential_coeff,inversePairedCoeff_top z hz]
      unfold C
      push_cast
      simp only [smul_eq_mul]
    · have h':∀ I:Finset (Fin n),pairCoords I≠S:=fun I hI=>h ⟨I,hI⟩
      rw [inversePairedProduct_zero _ _ h',PiLp.smul_apply,inversePairedExponential_zero _ _ h',smul_zero]
  have hn:=inversePairedProduct_norm (fun i=>inverseTopProbability (z i)) (fun i=>inverseTopProbability_bounds _)
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC] at hn
  have hCinv:C=‖inversePairedExponential z‖⁻¹:=by
    have hN:‖inversePairedExponential z‖≠0:=by intro h; rw [h,mul_zero] at hn; norm_num at hn
    field_simp [hN]
    exact hn
  rw [he,hCinv,Complex.ofReal_inv]

end YangEvenCuts
