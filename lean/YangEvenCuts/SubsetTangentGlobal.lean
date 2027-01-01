import YangEvenCuts.SubsetTangentPower
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subsetPowerF_Q (v:Form (2*n) 2) (j:ℕ):
    gradeEmbed (Q v j)=((‖subsetPowerF v j‖:ℂ)⁻¹) • subsetPowerF v j:=by
  unfold Q subsetPowerF
  rw [←gradeEmbed_smul]
  congr 1
  funext I
  unfold normForm
  rw [←gradeEmbed_norm,Real.sqrt_sq (norm_nonneg _)]
  simp [normForm]

theorem subsetUnit_frame (v:Form (2*n) 2) (hv:IsUnit v):
    ∃ (e:Frame (2*n)) (t:Fin n→ℝ), (∀ i,0≤t i) ∧ (∑ i,t i=1) ∧
      v=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i))):=by
  obtain ⟨e,b,hb,hs,he⟩:=twoForm_unit_frame n v hv
  refine ⟨e,fun i=>b i^2,fun i=>sq_nonneg _,hs,?_⟩
  rw [inverseFramePairForm]
  simp_rw [Real.sqrt_sq (hb _)]
  funext I
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he I

theorem subsetPowerF_pos_elem (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (r:ℕ)
    (h:0<‖subsetPowerF (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) r‖):
    0<subsetElem Finset.univ t r:=by
  have H:‖subsetPowerF (frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))) r‖^2=(r.factorial:ℝ)^2*subsetElem Finset.univ t r:=by
    unfold subsetPowerF
    rw [inverseFrame_twoPower_embed,frameExteriorMap_norm,gradeEmbed_norm,subset_power_normSq t ht]
  have hp:0<(r.factorial:ℝ)^2:=by positivity
  by_contra! hf
  have HH:=mul_nonpos_of_nonneg_of_nonpos hp.le hf
  rw [←H] at HH
  nlinarith

theorem subsetPower_global_raw (r:ℕ) (hr:1≤r) (x:PlaneFock n) (A:ℝ) (hA:0≤A)
    (hopt:∀ (g:Frame (2*n)) (w:Fin n→ℝ), (∀ i,0≤w i) → (∑ i,w i=1) →
      0<subsetElem Finset.univ w r → ‖Inner.inner ℂ (frameExteriorMap g (subsetQ w r)) x‖≤A):
    ∀ v:Form (2*n) 2,‖Inner.inner ℂ x (subsetPowerF v r)‖≤A*‖subsetPowerF v r‖:=by
  intro v
  by_cases hP:‖subsetPowerF v r‖=0
  · rw [norm_eq_zero.mp hP,inner_zero_right,norm_zero,norm_zero,mul_zero]
  have hP':0<‖subsetPowerF v r‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP)
  have hv:0<normSq v:=by
    by_contra! h
    have hv0: normSq v=0:=le_antisymm h (normSq_nonneg _)
    have hvz:v=0:=funext ((normSq_eq_zero_iff v).mp hv0)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:r≠0)
    rw [hvz,subsetPowerF_succ,gradeEmbed_zero,wedgeFock_zero_right,norm_zero] at hP'
    exact (lt_irrefl _ hP')
  let a:=pairNorm v
  let w:=normForm v
  have ha:0<a:=Real.sqrt_pos.mpr hv
  have hav:v=(a:ℂ) • w:=(pairNorm_normalization v hv).symm
  have hPscale:subsetPowerF v r=(a:ℂ)^r • subsetPowerF w r:=by rw [←subsetPowerF_smul,hav]
  have hPw:0<‖subsetPowerF w r‖:=by
    rw [hPscale,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hP'
    exact pos_of_mul_pos_right hP' (by positivity)
  obtain ⟨e,t,ht,hs,he⟩:=subsetUnit_frame w (normForm_unit v hv)
  have hE:0<subsetElem Finset.univ t r:=subsetPowerF_pos_elem e t ht r (by rw [←he]; exact hPw)
  have hQ:=hopt e t ht hs hE
  rw [←subset_frame_Q,←he,subsetPowerF_Q,inner_smul_left,norm_mul,starRingEnd_apply,norm_star,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPw] at hQ
  have hW:‖Inner.inner ℂ (subsetPowerF w r) x‖≤A*‖subsetPowerF w r‖:=by
    rw [←div_eq_inv_mul] at hQ
    exact (div_le_iff₀ hPw).mp hQ
  rw [hPscale,inner_smul_right,norm_mul,norm_smul,←inner_conj_symm x (subsetPowerF w r),starRingEnd_apply,norm_star]
  nlinarith only [mul_le_mul_of_nonneg_left hW (norm_nonneg ((a:ℂ)^r))]

end YangEvenCuts
