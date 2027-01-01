import YangEvenCuts.WickMixedLinear

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickMixed_hermitian_scaled (b D:ℝ) (hD:0≤D) (ξ:Reused.Fk (Fin d))
    (ht:∀ H:Matrix (Fin d) (Fin d) ℂ,H.IsHermitian → wickHSsq H=1→
      ‖centeredPhysicalOneBody b H ξ‖≤D)
    (H:Matrix (Fin d) (Fin d) ℂ) (hH:H.IsHermitian) :
    ‖centeredPhysicalOneBody b H ξ‖≤D*Real.sqrt (wickHSsq H) := by
  by_cases hz:wickHSsq H=0
  · have he: H=0:=(wickHSsq_zero_iff H).mp hz
    rw [he,map_zero,LinearMap.zero_apply,norm_zero]; positivity
  · let s:=Real.sqrt (wickHSsq H)
    have hs:0<s:=Real.sqrt_pos.2 (lt_of_le_of_ne (wickHSsq_nonneg H) (Ne.symm hz))
    let G:Matrix (Fin d) (Fin d) ℂ:=((s⁻¹:ℝ):ℂ) • H
    have hG:G.IsHermitian:=by
      change star G=G
      unfold G
      rw [star_smul,show star ((s⁻¹:ℝ):ℂ)=((s⁻¹:ℝ):ℂ) by simp [Complex.star_def]]
      exact congrArg (fun A:Matrix (Fin d) (Fin d) ℂ=>((s⁻¹:ℝ):ℂ) • A) hH
    have hG1:wickHSsq G=1:=by
      unfold G
      rw [wickHSsq_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le),inv_pow]
      have hsq:s^2=wickHSsq H:=Real.sq_sqrt (wickHSsq_nonneg H)
      rw [hsq,inv_mul_cancel₀ hz]
    have hh:=ht G hG hG1
    have hh':s⁻¹*‖centeredPhysicalOneBody b H ξ‖≤D:=by
      unfold G at hh
      rw [map_smul,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)] at hh
      exact hh
    change ‖centeredPhysicalOneBody b H ξ‖≤D*s
    apply (div_le_iff₀ hs).mp
    rw [div_eq_mul_inv,mul_comm]
    exact hh'

theorem wickMixed_general_bound (b D:ℝ) (hD:0≤D) (ξ:Reused.Fk (Fin d))
    (ht:∀ H:Matrix (Fin d) (Fin d) ℂ,H.IsHermitian → wickHSsq H=1→
      ‖centeredPhysicalOneBody b H ξ‖≤D)
    (H:Matrix (Fin d) (Fin d) ℂ) :
    ‖centeredPhysicalOneBody b H ξ‖≤2*D*Real.sqrt (wickHSsq H) := by
  have h₁:=wickMixed_hermitian_scaled b D hD ξ ht (wickHermPart H) (wickHermPart_hermitian H)
  have h₂:=wickMixed_hermitian_scaled b D hD ξ ht (wickSkewPart H) (wickSkewPart_hermitian H)
  have h₁':‖centeredPhysicalOneBody b (wickHermPart H) ξ‖≤D*Real.sqrt (wickHSsq H):=
    h₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (wickHermPart_HS_bound H)) hD)
  have h₂':‖centeredPhysicalOneBody b (wickSkewPart H) ξ‖≤D*Real.sqrt (wickHSsq H):=
    h₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (wickSkewPart_HS_bound H)) hD)
  conv_lhs=>rw [wickHermSkew_decomp H]
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  linarith

end
end YangEvenCuts
