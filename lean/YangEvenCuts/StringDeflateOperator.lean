import YangEvenCuts.StringDeflateTangent
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n m:ℕ}

theorem stringLocalFock_smul (e:Fin m↪Fin n) (a:ℕ) (f:Finset (Fin n)→ℂ) (c:ℂ):
    stringLocalFock e a (fun I=>c*f I)=c • stringLocalFock e a f:=by
  unfold stringLocalFock
  rw [←gradeEmbed_smul]
  congr 1
  funext I
  unfold embedPaired stringLocalPaired
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs <;> simp

theorem stringC_pos (v:Form (2*m) 2) (j:ℕ) (hm:0<m) (hj:j≤m) (hp:0<normSq (twoPower v j)):
    0<stringC v j:=by
  unfold stringC
  exact div_pos (Real.sqrt_pos.mpr hp) (mul_pos (by positivity) (Real.sqrt_pos.mpr (stringFlat_pos m j hm hj)))

theorem stringMap_perp_bound (v:Form (2*m) 2) (hv:IsUnit v) (hm:2≤m) (p k:ℕ) (h:p+k≤m) (hpk:0<p+k)
    (hp:0<normSq (twoPower v p)) (hk:0<normSq (twoPower v (p+k)))
    (g:PlaneFock m) (hg:g∈stringGrade m p) (hperp:Inner.inner ℂ (subsetPowerF v p) g=0):
    let b:=stringC v (p+k)/stringC v p
    ‖stringMap v p k g‖^2≤((stringB m p k+1-b^2)/b^2)*‖g‖^2:=by
  let b:=stringC v (p+k)/stringC v p
  have hb:0<b:=div_pos (stringC_pos v _ (by omega) h hk) (stringC_pos v _ (by omega) (by omega) hp)
  let e:=gradeEmbed (Q v p)
  have he1:‖e‖=1:=subsetQ_norm_general v p hp
  have hT:=stringMap_normalized_power v p k (by omega) h hp hk
  have hTnorm:‖stringMap v p k e‖=b:=by
    change ‖stringMap v p k (gradeEmbed (Q v p))‖=b
    rw [hT,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,subsetQ_norm_general v (p+k) hk,mul_one]
  have hperp':Inner.inner ℂ e g=0:=by
    have H:=subset_normalizedPower_mul v p hp
    have hscalar:((Real.sqrt (normSq (twoPower v p)):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    have H':((Real.sqrt (normSq (twoPower v p)):ℝ):ℂ) • e=subsetPowerF v p:=H
    rw [←H',inner_smul_left] at hperp
    exact (mul_eq_zero.mp hperp).resolve_left (by simpa using star_ne_zero.mpr hscalar)
  by_cases hg0:g=0
  · simp [hg0]
  let g':=((‖g‖:ℂ)⁻¹) • g
  have hn:0<‖g‖:=norm_pos_iff.mpr hg0
  have hg'1:‖g'‖=1:=by unfold g'; rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  have hg'grade:g'∈stringGrade m p:=(stringGrade m p).smul_mem _ hg
  have hg'perp:Inner.inner ℂ g' e=0:=by
    rw [←inner_conj_symm,show Inner.inner ℂ e g'=0 by unfold g'; rw [inner_smul_right,hperp',mul_zero],map_zero]
  have hpos:0<‖stringMap v p k e‖^2:=by rw [hTnorm]; positivity
  have H:=(stringMap_transport v hv hm p k h hpk e g' (stringGrade_embed _ _) hg'grade he1 hg'1 hg'perp hpos).1
  rw [hTnorm] at H
  unfold g' at H
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,mul_pow,inv_pow] at H
  have HH:= (inv_mul_le_iff₀ (sq_pos_of_pos hn)).mp H
  exact HH.trans_eq (by ring)

theorem stringLocalQ_scaled (e:Fin m↪Fin n) (z:Fin n→ℝ) (a:ℕ)
    (h:0<normSq (twoPower (inversePairForm z) a)):
    stringLocalFock e a (fun I=>gradeEmbed (Q (inversePairForm z) a) (pairCoords I))=
      ((Real.sqrt (normSq (twoPower (inversePairForm z) a)):ℂ)⁻¹) •
        subsetPowerF (inversePairForm (fun i=>z (e i))) a:=by
  have h0:((Real.sqrt (normSq (twoPower (inversePairForm z) a)):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr h).ne'
  have HQ:gradeEmbed (Q (inversePairForm z) a)=
    ((Real.sqrt (normSq (twoPower (inversePairForm z) a)):ℂ)⁻¹) • subsetPowerF (inversePairForm z) a:=by
    rw [subsetPowerF,←subset_normalizedPower_mul _ _ h,smul_smul,inv_mul_cancel₀ h0,one_smul]
  rw [HQ]
  simp only [PiLp.smul_apply,smul_eq_mul,stringLocalFock_smul,stringLocal_power]

end YangEvenCuts
