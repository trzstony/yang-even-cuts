import YangEvenCuts.StringSecondSingular
import YangEvenCuts.StringScale
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
variable {n:ℕ}

noncomputable def stringStep (v:Form (2*n) 2) (p:ℕ):FockOp n:=
  ((Real.sqrt (pairKappa n (p+1)):ℂ)⁻¹) • star (twoFormLower v)

noncomputable def stringMap (v:Form (2*n) 2) (p:ℕ):ℕ→FockOp n
  | 0 => 1
  | k+1 => stringStep v (p+k)*stringMap v p k

theorem stringStep_apply (v:Form (2*n) 2) (p:ℕ) (x:PlaneFock n):
    stringStep v p x=((Real.sqrt (pairKappa n (p+1)):ℂ)⁻¹) • star (twoFormLower v) x:=rfl

theorem stringStep_contraction (v:Form (2*n) 2) (hv:IsUnit v) (p:ℕ) (hp:p<n) (x:Form (2*n) (2*p)):
    ‖stringStep v p (gradeEmbed x)‖≤‖gradeEmbed x‖:=by
  have H:=pairAffine_creation_cap hp v hv x
  have hk:=stringKappa_pos n p hp
  have hs:0<Real.sqrt (pairKappa n (p+1)):=Real.sqrt_pos.mpr hk
  rw [stringStep_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,inv_pow,Real.sq_sqrt hk.le]
  exact (inv_mul_le_iff₀ hk).mpr H

theorem stringStep_second (v:Form (2*n) 2) (hv:IsUnit v) (hn:2≤n) (p:ℕ) (hp:p<n)
    (x:Form (2*n) (2*p)) (ho:Inner.inner ℂ (subsetPowerF v p) (gradeEmbed x)=0):
    ‖stringStep v p (gradeEmbed x)‖^2≤(n:ℝ)*p/(((n:ℝ)-1)*((p:ℝ)+1))*‖gradeEmbed x‖^2:=by
  have H:=stringSecond_actual n hn v hv p hp x ho
  have hk:=stringKappa_pos n p hp
  have hs:=Real.sqrt_pos.mpr hk
  rw [stringStep_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_pow,inv_pow,Real.sq_sqrt hk.le]
  refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hk.le)).trans_eq ?_
  unfold stringSecondCap pairKappa
  push_cast
  have hD:(n:ℝ)-p≠0:=by
    have H:(p:ℝ)<n:=by exact_mod_cast hp
    linarith
  have hN:(n:ℝ)-1≠0:=by
    have H:(2:ℝ)≤n:=by exact_mod_cast hn
    linarith
  have hP:(p:ℝ)+1≠0:=by positivity
  have hN0:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have hD':-(p:ℝ)+n≠0:=by
    intro hh
    apply hD
    linarith only [hh]
  field_simp [hD,hN,hP,hN0,hD']
  <;> ring_nf
  <;> field_simp [hD']
  <;> ring

theorem string_creation_all (v:Form (2*n) 2) (x:PlaneFock n):
    star (twoFormLower v) x=wedgeFock (gradeEmbed v) x:=subset_twoForm_creation v x

theorem stringMap_formula (v:Form (2*n) 2) (p k:ℕ) (h:p+k≤n) (x:PlaneFock n):
    stringMap v p k x=((Real.sqrt (stringKappaProduct n p k):ℂ)⁻¹) • wedgeFock (subsetPowerF v k) x:=by
  induction k with
  | zero=>simp [stringMap,stringKappaProduct,subsetPowerF_zero,wedgeFock_vacuum_left]
  | succ k ih=>
    rw [stringMap,mul_apply_eq_comp,ih (by omega),stringStep_apply,map_smul,smul_smul,string_creation_all,
      ←wedgeFock_assoc,←string_creation_all,string_creation_power,stringKappaProduct]
    have h1:=stringKappaProduct_pos n p k (by omega)
    have h2:=stringKappa_pos n (p+k) (by omega)
    rw [Real.sqrt_mul h1.le,Complex.ofReal_mul,mul_inv_rev]

theorem stringPower_add (v:Form (2*n) 2) (p k:ℕ):
    wedgeFock (subsetPowerF v k) (subsetPowerF v p)=subsetPowerF v (p+k):=by
  induction k with
  | zero=>simp [subsetPowerF_zero,wedgeFock_vacuum_left]
  | succ k ih=>
    rw [←string_creation_power, string_creation_all, wedgeFock_assoc, ih, ←string_creation_all, string_creation_power,Nat.add_assoc]

end YangEvenCuts
