import YangEvenCuts.PrimitiveSectorBound

namespace YangEvenCuts
open scoped BigOperators

theorem primitive_mode_index (d q i:ℕ) (hq:0<q) (hd:2*q≤d) :
    let t:=1-particleFraction d q
    let k:=⌊(i:ℝ)/t⌋₊
    i≤k ∧ k≤2*i ∧ (i:ℝ)≤((k:ℝ)+1)*t ∧ ((k:ℝ)+1)*t≤(i:ℝ)+1 := by
  let t:=1-particleFraction d q
  let k:=⌊(i:ℝ)/t⌋₊
  have ht:0<t:=by linarith [particleFraction_le_half d q hq hd]
  have ht1:t≤1:=by linarith [particleFraction_pos d q hq hd]
  have hhalf:1/2≤t:=by linarith [particleFraction_le_half d q hq hd]
  have hk₁:(k:ℝ)≤(i:ℝ)/t:=Nat.floor_le (by positivity)
  have hk₂:(i:ℝ)/t<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have hi':i≤k:=Nat.le_floor (by
    apply (le_div_iff₀ ht).mpr
    nlinarith [mul_nonneg (show 0≤(i:ℝ) by positivity) (sub_nonneg.mpr ht1)])
  have hk':(k:ℝ)*t ≤ (i:ℝ) :=(le_div_iff₀ ht).mp hk₁
  have hk'':(i:ℝ) < ((k:ℝ)+1)*t :=(div_lt_iff₀ ht).mp hk₂
  have hk2:(k:ℝ)≤2*(i:ℝ):=by
    nlinarith [mul_nonneg (show 0≤(k:ℝ) by positivity) (sub_nonneg.mpr hhalf)]
  exact ⟨hi',by exact_mod_cast hk2,hk''.le,by nlinarith⟩

theorem primitiveE_upper_small (f:Form d q) (hf:normSq f=1) (hq:0<q) (hd:2*q≤d) (i:ℕ) (hi:4*i≤q) :
    primitiveE f i≤288*(1+(i:ℝ))*Real.exp (8*(i:ℝ)^2/(q:ℝ)) := by
  let t:=1-particleFraction d q
  let k:=⌊(i:ℝ)/t⌋₊
  have ht:0<t:=by linarith [particleFraction_le_half d q hq hd]
  have ht1:t<1:=by linarith [particleFraction_pos d q hq hd]
  have hmode:=primitive_mode_index d q i hq hd
  change i≤k ∧ k≤2*i ∧ (i:ℝ)≤((k:ℝ)+1)*t ∧ ((k:ℝ)+1)*t≤(i:ℝ)+1 at hmode
  have hkq:k≤q:=by omega
  have hk2:2*k≤q:=by omega
  have hml:=primitiveBinomial_mode_lower k i hmode.1 t ht ht1 hmode.2.2.1 hmode.2.2.2
  have hratio:=primitiveRatio_lower_exp d q i k hq hd hmode.1 hkq hk2
  have hE:=primitiveE_nonneg f i hd hq
  have hb:=particleFraction_pos d q hq hd
  have hsingle:(k.choose i:ℝ)*t^i*primitiveRatio d q i k*primitiveE f i≤normalizedSectorPurity f k:=by
    rw [normalizedSectorPurity_expansion f hd hq k hkq]
    exact Finset.single_le_sum (fun j _=>mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.le _)) (primitiveRatio_nonneg _ _ _ _))
      (primitiveE_nonneg f j hd hq)) (Finset.mem_range.mpr (by omega))
  have hmul:primitiveBinomialMass k t i*Real.exp (-2*(k:ℝ)^2/(q:ℝ))*primitiveE f i≤normalizedSectorPurity f k:=by
    apply le_trans _ hsingle
    unfold primitiveBinomialMass
    rw [show 1-t=particleFraction d q by unfold t; ring]
    rw [mul_assoc ((k.choose i:ℝ)*t^i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hE
  have hsector:=normalizedSectorPurity_mode_bound f hf (by omega) k hkq
  have htotal: (12*Real.sqrt (1+(k:ℝ)*t))⁻¹*Real.exp (-2*(k:ℝ)^2/(q:ℝ))*primitiveE f i≤12*Real.sqrt (1+(k:ℝ)):=by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hml (Real.exp_pos _).le) hE).trans (hmul.trans hsector)
  have hroot:0<12*Real.sqrt (1+(k:ℝ)*t):=by positivity
  have hex:0<Real.exp (-2*(k:ℝ)^2/(q:ℝ)):=Real.exp_pos _
  have hh:primitiveE f i≤12*Real.sqrt (1+(k:ℝ))*(12*Real.sqrt (1+(k:ℝ)*t))*Real.exp (2*(k:ℝ)^2/(q:ℝ)):=by
    have h' := mul_le_mul_of_nonneg_right htotal hroot.le
    have he: (12*Real.sqrt (1+(k:ℝ)*t))⁻¹*Real.exp (-2*(k:ℝ)^2/(q:ℝ))*primitiveE f i*(12*Real.sqrt (1+(k:ℝ)*t))=
        Real.exp (-2*(k:ℝ)^2/(q:ℝ))*primitiveE f i:=by field_simp
    rw [he] at h'
    apply le_of_mul_le_mul_left _ hex
    have hcancel:Real.exp (-2*(k:ℝ)^2/(q:ℝ))*(12*Real.sqrt (1+(k:ℝ))*(12*Real.sqrt (1+(k:ℝ)*t))*Real.exp (2*(k:ℝ)^2/(q:ℝ)))=
        12*Real.sqrt (1+(k:ℝ))*(12*Real.sqrt (1+(k:ℝ)*t)):=by
      rw [show -2*(k:ℝ)^2/(q:ℝ)= -(2*(k:ℝ)^2/(q:ℝ)) by ring,Real.exp_neg]
      field_simp
    rw [hcancel]
    exact h'
  have hk':(k:ℝ)≤2*(i:ℝ):=by exact_mod_cast hmode.2.1
  have hroots:Real.sqrt (1+(k:ℝ)*t)≤Real.sqrt (1+(k:ℝ)):=Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (show 0≤(k:ℝ) by positivity) (sub_nonneg.mpr ht1.le)])
  have hfactor:12*Real.sqrt (1+(k:ℝ))*(12*Real.sqrt (1+(k:ℝ)*t))≤288*(1+(i:ℝ)):=by
    have he:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroots (by norm_num:0≤(12:ℝ))) (by positivity:0≤12*Real.sqrt (1+(k:ℝ)))
    rw [show 12*Real.sqrt (1+(k:ℝ))*(12*Real.sqrt (1+(k:ℝ)))=144*(Real.sqrt (1+(k:ℝ)))^2 by ring,Real.sq_sqrt (by positivity)] at he
    linarith
  have hqpos:0<(q:ℝ):=by exact_mod_cast hq
  have he2:Real.exp (2*(k:ℝ)^2/(q:ℝ))≤Real.exp (8*(i:ℝ)^2/(q:ℝ)):=by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right hqpos).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show 0≤2*(i:ℝ)+(k:ℝ) by positivity)]
  exact hh.trans (mul_le_mul hfactor he2 (Real.exp_pos _).le (by positivity))

end YangEvenCuts
