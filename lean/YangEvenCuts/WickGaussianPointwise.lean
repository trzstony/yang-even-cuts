import YangEvenCuts.WickOperatorPower
import YangEvenCuts.WickFamilySymmetricBound

namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {d:ℕ}

noncomputable def wickGaussianCoefficient (g:ι→ℝ) (x:ι→ℝ×ℝ) (i:ι) : ℂ :=
  (Real.sqrt (g i):ℂ)*wickPolarPoint (x i)

theorem wickGaussianCoefficient_mass (g:ι→ℝ) (hg:∀ i,0≤g i) (x:ι→ℝ×ℝ) :
    (∑ i,‖wickGaussianCoefficient g x i‖^2)=wickGaussianR g x := by
  unfold wickGaussianR
  apply Finset.sum_congr rfl
  intro i _
  rw [wickGaussianCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hg i)]

theorem wickGaussian_pointwise_bound (g:ι→ℝ) (hg:∀ i,0≤g i)
    (A:ι→WickOp d) (ξ:Reused.Fk (Fin d)) {s:ℕ} (hs:0<s)
    (hword:∀ z:ι→ℂ,(∑ i,‖z i‖^2)=1→‖((∑ i,z i • A i)^s) ξ‖≤1)
    (x:ι→ℝ×ℝ) :
    ‖wickGaussianPolynomial g (wickSampleWord A ξ (s:=s)) x‖^2≤wickGaussianR g x^s := by
  rw [←wickOperatorPower_polynomial]
  change ‖((∑ i,wickGaussianCoefficient g x i • A i)^s) ξ‖^2≤_
  let R:=wickGaussianR g x
  have hR:0≤R:=wickGaussianR_nonneg g hg x
  have hm:∑ i,‖wickGaussianCoefficient g x i‖^2=R:=wickGaussianCoefficient_mass g hg x
  by_cases hR0:R=0
  · have hz (i:ι):wickGaussianCoefficient g x i=0:=by
      have hh:=Finset.single_le_sum (f:=fun i=>‖wickGaussianCoefficient g x i‖^2)
        (fun k _=>sq_nonneg _) (Finset.mem_univ i)
      rw [hm,hR0] at hh
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (wickGaussianCoefficient g x i)])
    change _≤R^s
    simp [hz,hR0,hs.ne']
  · have hRp:0<R:=lt_of_le_of_ne hR (Ne.symm hR0)
    let t:=Real.sqrt R
    have ht:0<t:=Real.sqrt_pos.2 hRp
    have ht2:t^2=R:=Real.sq_sqrt hR
    let z:ι→ℂ:=fun i=>((t:ℂ)⁻¹)*wickGaussianCoefficient g x i
    have hz (i:ι):(t:ℂ)*z i=wickGaussianCoefficient g x i:=by
      unfold z
      rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast ht.ne'),one_mul]
    have hzmass:∑ i,‖z i‖^2=1:=by
      unfold z
      simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.le,mul_pow,←Finset.mul_sum,hm]
      rw [inv_pow,ht2,inv_mul_cancel₀ hR0]
    have hh:=hword z hzmass
    have hsum:(∑ i,wickGaussianCoefficient g x i • A i)=(t:ℂ) • (∑ i,z i • A i):=by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul,hz]
    rw [hsum,smul_pow,LinearMap.smul_apply,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.le,mul_pow,
      ←pow_mul,pow_mul']
    have hpow:‖((∑ i,z i • A i)^s) ξ‖^2≤1:=by nlinarith [norm_nonneg (((∑ i,z i • A i)^s) ξ)]
    change _≤R^s
    rw [ht2]
    simpa using mul_le_mul_of_nonneg_left hpow (pow_nonneg hR s)

end
end YangEvenCuts
