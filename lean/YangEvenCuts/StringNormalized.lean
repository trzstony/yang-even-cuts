import YangEvenCuts.StringMaps
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
variable {n:ℕ}

noncomputable def stringC (v:Form (2*n) 2) (j:ℕ):ℝ:=
    Real.sqrt (normSq (twoPower v j))/((j.factorial:ℝ)*Real.sqrt (subsetFlat n j))

theorem stringC_sq (v:Form (2*n) 2) (j:ℕ) (hn:0<n) (hj:j≤n):
    stringC v j^2=normSq (twoPower v j)/((j.factorial:ℝ)^2*subsetFlat n j):=by
  unfold stringC
  rw [div_pow,mul_pow,Real.sq_sqrt (normSq_nonneg _),Real.sq_sqrt (stringFlat_pos n j hn hj).le]

theorem stringMap_normalized_operator (v:Form (2*n) 2) (p k:ℕ) (hn:0<n) (h:p+k≤n)
    (hk:0<normSq (twoPower v k)) (x:PlaneFock n):
    stringMap v p k x=((stringC v k/Real.sqrt (yang k p (n-p-k)):ℝ):ℂ) • wedgeFock (gradeEmbed (Q v k)) x:=by
  rw [stringMap_formula v p k h,subsetPowerF,←subset_normalizedPower_mul v k hk,wedgeFock_smul_left,smul_smul,
      stringFlat_yang n p k hn h,Real.sqrt_mul (yang_pos _ _ _).le,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  congr 1
  unfold stringC
  push_cast
  have hY:0<Real.sqrt (yang k p (n-p-k)):=Real.sqrt_pos.mpr (yang_pos _ _ _)
  have hF:0<Real.sqrt (subsetFlat n k):=Real.sqrt_pos.mpr (stringFlat_pos n k hn (by omega))
  have hcF:(Real.sqrt (subsetFlat n k):ℂ)≠0:=by exact_mod_cast hF.ne'
  have hcY:(Real.sqrt (yang k p (n-p-k)):ℂ)≠0:=by exact_mod_cast hY.ne'
  field_simp [hcF,hcY]
  <;> ring

theorem stringMap_normalized_power (v:Form (2*n) 2) (p k:ℕ) (hn:0<n) (h:p+k≤n)
    (hp:0<normSq (twoPower v p)) (hm:0<normSq (twoPower v (p+k))):
    stringMap v p k (gradeEmbed (Q v p))=((stringC v (p+k)/stringC v p:ℝ):ℂ) • gradeEmbed (Q v (p+k)):=by
  have hP:0<Real.sqrt (normSq (twoPower v p)):=Real.sqrt_pos.mpr hp
  have hPc:(Real.sqrt (normSq (twoPower v p)):ℂ)≠0:=by exact_mod_cast hP.ne'
  have hpEq:gradeEmbed (Q v p)=((Real.sqrt (normSq (twoPower v p)):ℂ)⁻¹) • subsetPowerF v p:=by
    rw [subsetPowerF,←subset_normalizedPower_mul v p hp,smul_smul,inv_mul_cancel₀ hPc,one_smul]
  rw [hpEq,map_smul,stringMap_formula v p k h,stringPower_add,subsetPowerF,←subset_normalizedPower_mul v (p+k) hm,smul_smul,smul_smul,
    stringKappaProduct_flat n p k hn h,Real.sqrt_div (mul_nonneg (sq_nonneg _) (stringFlat_pos n (p+k) hn h).le),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  congr 1
  unfold stringC
  push_cast
  have hFp:0<Real.sqrt (subsetFlat n p):=Real.sqrt_pos.mpr (stringFlat_pos n p hn (by omega))
  have hFm:0<Real.sqrt (subsetFlat n (p+k)):=Real.sqrt_pos.mpr (stringFlat_pos n (p+k) hn h)
  have hcp:(Real.sqrt (subsetFlat n p):ℂ)≠0:=by exact_mod_cast hFp.ne'
  have hcm:(Real.sqrt (subsetFlat n (p+k)):ℂ)≠0:=by exact_mod_cast hFm.ne'
  field_simp [hPc,hcp,hcm]
  <;> ring

end YangEvenCuts
